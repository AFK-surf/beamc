/-
LIT-SYMS-POST-GLUE (B3; lead's ruling (b) 12-18 14:35, statement 12-19 10:08): the literal symbols
and literal areas are checked on the **written object** (#1966, `encode::verify::objlits`), after
the driver's entry glue, against the snapshot core's certified entry took of the image.

The object is not the image shifted back: the glue repacks `.rodata` before the literal area
(hello88: every `.rodata` symbol after the repacked range moves by −640,464 B, SF 12-18), so the
check compares each `beamc_lit_n`'s place **relative to `beamc_pure_literals`** (`place_of`:
`.rodata` offset minus the pure area's offset, `.bss` offset as is). What this file gives
LIT-VALUE-FROM-VERIFY (1):

* `verify_object_literals_view`: an accepted object has a `data_view` the check accepted;
* `objlits_areas`: the view's literal areas are the image's (`same_areas`, header and `.bss` size);
* `objlits_places`: each literal symbol of the view is local, of size 0, the only one of its
  number, and sits at the image's symbol's relative place (the pure area offsets `pi` / `pv` exist:
  `snapshot` and `check` compute them);
* `objlits_references`: every relocation of the view naming a literal symbol names one the view
  defines, and no name the object leaves undefined is a literal or literal-area name.

So the address the linker gives `beamc_lit_n` is the object's pure area's address plus the image's
relative place (TCB-LINK's clause LINK-DATA, read on the object's own symbol table, which
`data_view` decodes; no new trusted sentence, lead 12-19 10:08).
-/
import BeamcCore.Verify.Funs
import BeamcProofs.Opt.EscapeLoop

open Aeneas Aeneas.Std Result

namespace BeamcProofs.EncodeVerify.ObjLits

open BeamcCore.Verify

private theorem bind_eq_ok {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x <;> simp

/-- The literal number a symbol's name gives (`beamc_lit_n`), as the checks read it. -/
def litIndexOf (s : encode.DefinedSymbol) : Result (Option Std.U32) := do
  let s1 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s.name
  encode.verify.lits.literal_index s1

/-- An accepted object has a `data_view` that `check` accepted against the snapshot. -/
theorem verify_object_literals_view {snap : encode.verify.objlits.LitSnapshot}
    {bytes : Slice Std.U8}
    (h : encode.verify.objlits.verify_object_literals snap bytes = ok (.Ok ())) :
    ∃ v, encode.verify.objfile.data_view bytes = ok (some v) ∧
      encode.verify.objlits.check snap v.data (alloc.vec.Vec.deref v.outside) = ok (.Ok ()) := by
  unfold encode.verify.objlits.verify_object_literals at h
  obtain ⟨o, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none =>
    exfalso
    obtain ⟨ce, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | some v => exact ⟨v, hv, h⟩


/-! ## Vector and list facts -/

private theorem vidx {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    v.val[i.val]? = some x := by
  obtain ⟨hi, e⟩ := BeamcProofs.Ssa.vidx_ok v i x h
  rw [e]; exact List.getElem?_eq_getElem hi

private theorem vidx_mut {α} {v : alloc.vec.Vec α} {i : Std.Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) :
    i.val < v.val.length ∧ ∀ y, (p.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := (bind_eq_ok _ _ _).mp h
  have hx' : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
    rw [alloc.vec.Vec.index_slice_index]; exact hx
  obtain ⟨hi, _⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hx'
  refine ⟨hi, fun y => ?_⟩
  rw [← Result.ok_injective h]
  simp

private theorem resize_val {α} (c : core.clone.Clone α) {v w : alloc.vec.Vec α} {n : Std.Usize} {x : α}
    (hc : c.clone x = ok x)
    (h : alloc.vec.Vec.resize c v n x = ok w) : w.val = v.val.resize n.val x := by
  have s := alloc.vec.Vec.resize_spec c v n x hc
  rw [h] at s
  have := (WP.spec_ok w).mp s
  simpa using this

private theorem resize_none {α} {l : List (Option α)} {n k : Nat} {a : α}
    (h : (l.resize n none)[k]? = some (some a)) : l[k]? = some (some a) := by
  unfold List.resize at h
  simp only [ge_iff_le, Nat.zero_le, ↓reduceIte] at h
  by_cases hk : k < (l.take n).length
  · rw [List.getElem?_append_left hk, List.getElem?_take] at h
    split at h
    · exact h
    · simp at h
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at h
    split at h <;> simp at h

private theorem cast_usize {n : Std.U32} {li : Std.Usize}
    (h : lift (UScalar.cast .Usize n) = ok li) : li.val = n.val := by
  have := Result.ok_injective h
  rw [← this]; simp only [UScalar.cast_val_eq, UScalarTy.numBits]
  have hb : n.val < 2 ^ 32 := by have := n.hBounds; simpa [UScalarTy.numBits] using this
  have hp : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  exact Nat.mod_eq_of_lt (by omega)

private theorem add1 {k k1 : Std.Usize} (h : k + 1#usize = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  rw [h] at this; simp at this; simpa using this.2.1

private theorem sec_eq_true {a b : encode.SymSection}
    (h : encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq a b = ok true) : a = b := by
  unfold encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq at h
  cases a <;> cases b <;> simp_all [encode.SymSection.read_discriminant]

private theorem litat_eq_true {a b : encode.verify.objlits.LitAt}
    (h : encode.verify.objlits.LitAt.Insts.CoreCmpPartialEqLitAt.eq a b = ok true) : a = b := by
  unfold encode.verify.objlits.LitAt.Insts.CoreCmpPartialEqLitAt.eq at h
  split at h
  · rename_i ho
    have := sec_eq_true h
    cases a; cases b; simp_all
  · simp at h

/-- The literal number of a symbol, read in two steps as the loops do. -/
private theorem litIndexOf_of {s : encode.DefinedSymbol} {s1 : Str} {o : Option Std.U32}
    (h1 : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s.name = ok s1)
    (h2 : encode.verify.lits.literal_index s1 = ok o) : litIndexOf s = ok o := by
  unfold litIndexOf; rw [h1, bind_ok, h2]

/-! ## `image_places`: each recorded place is an image literal symbol's -/

/-- `places` records, at index `k`, only the relative place of an image symbol numbered `k`. -/
def PlacesOf (img : encode.CompiledProgram) (pi : Std.U32)
    (places : List (Option encode.verify.objlits.LitAt)) : Prop :=
  ∀ (k : Nat) a, places[k]? = some (some a) → ∃ t ∈ img.symbols.val, ∃ n : Std.U32, n.val = k ∧
    litIndexOf t = ok (some n) ∧ encode.verify.objlits.place_of t pi = ok (some a)

theorem image_places_loop_spec {img : encode.CompiledProgram} {pi : Std.U32} :
    ∀ places ok1 i r, PlacesOf img pi places.val →
      encode.verify.objlits.image_places_loop img pi places ok1 i = ok r →
      PlacesOf img pi r.1.val := by
  intro places ok1 i r h0 hl
  unfold encode.verify.objlits.image_places_loop at hl
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => PlacesOf img pi x.1.val)
    (fun y => PlacesOf img pi y.1.val) ?_ ?_ (places, ok1, i) r h0 hl
  · rintro ⟨pl, o, k⟩ x' hI hb
    unfold encode.verify.objlits.image_places_loop.body at hb
    by_cases hk : k < alloc.vec.Vec.len img.symbols
    swap
    · simp only [hk, ↓reduceIte] at hb; cases Result.ok_injective hb
    simp only [hk, ↓reduceIte] at hb
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb
    simp only [↓reduceIte] at hb
    obtain ⟨s, hs, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨s1, hs1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨on, hon, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨⟨pl1, ok2⟩, hm, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k2, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    show PlacesOf img pi pl1.val
    cases on with
    | none => cases Result.ok_injective hm; exact hI
    | some n =>
      simp only at hm
      obtain ⟨li, hli, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have liv := cast_usize hli
      obtain ⟨pl2, hpl2, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have P2 : PlacesOf img pi pl2.val := by
        split at hpl2
        · obtain ⟨n1, -, hpl2⟩ := (bind_eq_ok _ _ _).mp hpl2
          have e := resize_val _ rfl hpl2
          intro k a hk
          rw [e] at hk
          exact hI k a (resize_none hk)
        · cases Result.ok_injective hpl2; exact hI
      obtain ⟨o1, ho1, hm⟩ := (bind_eq_ok _ _ _).mp hm
      cases o1 with
      | none => cases Result.ok_injective hm; exact P2
      | some a1 =>
        simp only at hm
        obtain ⟨o2, -, hm⟩ := (bind_eq_ok _ _ _).mp hm
        obtain ⟨⟨x0, back⟩, hbk, hm⟩ := (bind_eq_ok _ _ _).mp hm
        cases Result.ok_injective hm
        obtain ⟨-, hset⟩ := vidx_mut hbk
        intro k a hk
        rw [hset] at hk
        by_cases ek : k = li.val
        · subst ek
          rw [List.getElem?_set_self (by have := (vidx_mut hbk).1; omega)] at hk
          cases hk
          have hsm := vidx hs
          exact ⟨s, List.mem_of_getElem? hsm, n, liv.symm, litIndexOf_of hs1 hon, ho1⟩
        · rw [List.getElem?_set_ne (Ne.symm ek)] at hk
          exact P2 k a hk
  · rintro ⟨pl, o, k⟩ y hI hb
    unfold encode.verify.objlits.image_places_loop.body at hb
    by_cases hk : k < alloc.vec.Vec.len img.symbols
    swap
    · simp only [hk, ↓reduceIte] at hb; cases Result.ok_injective hb; exact hI
    simp only [hk, ↓reduceIte] at hb
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb; exact hI
    simp only [↓reduceIte] at hb
    obtain ⟨s, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨s1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨on, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb

theorem image_places_spec {img : encode.CompiledProgram} {pi : Std.U32}
    {places : alloc.vec.Vec (Option encode.verify.objlits.LitAt)}
    (h : encode.verify.objlits.image_places img = ok (.Ok places))
    (hpi : encode.verify.objlits.pure_offset img = ok (.Ok pi)) : PlacesOf img pi places.val := by
  unfold encode.verify.objlits.image_places at h
  rw [hpi] at h
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨x, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases x with ⟨pl, o⟩
  cases o
  · exfalso
    change (do
      let ce ← encode.verify.verr _
      ok (core.result.Result.Err ce)) = _ at h
    obtain ⟨ce, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · change ok (core.result.Result.Ok pl) = _ at h
    cases Result.ok_injective h
    exact image_places_loop_spec _ _ _ _ (by intro k a hk; simp [alloc.vec.Vec.new] at hk) hl

theorem snapshot_places {img : encode.CompiledProgram} {snap : encode.verify.objlits.LitSnapshot}
    (hs : encode.verify.objlits.snapshot img = ok (.Ok snap)) :
    encode.verify.objlits.image_places img = ok (.Ok snap.places) := by
  unfold encode.verify.objlits.snapshot at hs
  obtain ⟨r0, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases r0 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hs
  obtain ⟨r1, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
  | Ok di =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hs
  obtain ⟨b, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨ce, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
    cases Result.ok_injective hs
  | true =>
  simp only [↓reduceIte] at hs
  obtain ⟨r2, h2, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases r2 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
  | Ok places =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hs
  obtain ⟨refs, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases Result.ok_injective hs
  exact h2

/-- The snapshot's `refs` are `image_refs` of the image. -/
theorem snapshot_refs {img : encode.CompiledProgram} {snap : encode.verify.objlits.LitSnapshot}
    (hs : encode.verify.objlits.snapshot img = ok (.Ok snap)) :
    encode.verify.objlits.image_refs img = ok snap.refs := by
  unfold encode.verify.objlits.snapshot at hs
  obtain ⟨r0, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases r0 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hs
  obtain ⟨r1, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
  | Ok di =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hs
  obtain ⟨b, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨ce, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
    cases Result.ok_injective hs
  | true =>
  simp only [↓reduceIte] at hs
  obtain ⟨r2, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases r2 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
  | Ok places =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hs
  obtain ⟨refs, hrefs, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases Result.ok_injective hs
  exact hrefs


/-! ## `object_places`: each view literal symbol is checked against its recorded place -/

/-- Symbol `i` of the view, if a literal symbol numbered `n`, is local, of size 0, and at the
place `places` records for `n`. -/
def GoodAt (view : encode.CompiledProgram) (places : List (Option encode.verify.objlits.LitAt))
    (pv : Std.U32) (i : Nat) : Prop :=
  ∀ s n, view.symbols.val[i]? = some s → litIndexOf s = ok (some n) →
    s.global = false ∧ s.size = 0#u32 ∧ ∃ a, places[n.val]? = some (some a) ∧
      encode.verify.objlits.place_of s pv = ok (some a)

/-- Literal number `k` among the first `m` symbols of the view. -/
def LitAmong (view : encode.CompiledProgram) (m k : Nat) : Prop :=
  ∃ i < m, ∃ s n, view.symbols.val[i]? = some s ∧ litIndexOf s = ok (some n) ∧ n.val = k

/-- No two of the first `m` symbols of the view share a literal number. -/
def UniqAmong (view : encode.CompiledProgram) (m : Nat) : Prop :=
  ∀ i j s s' n, i < m → j < m → view.symbols.val[i]? = some s → view.symbols.val[j]? = some s' →
    litIndexOf s = ok (some n) → litIndexOf s' = ok (some n) → i = j

private theorem litIndexOf_det {s : encode.DefinedSymbol} {a b : Option Std.U32}
    (ha : litIndexOf s = ok a) (hb : litIndexOf s = ok b) : a = b := by
  rw [ha] at hb; exact Result.ok_injective hb

theorem object_places_loop_spec {view : encode.CompiledProgram}
    {places : Slice (Option encode.verify.objlits.LitAt)} {pv : Std.U32} :
    ∀ seen i r,
      seen.val.length = places.val.length →
      (∀ k, seen.val[k]? = some true ↔ LitAmong view i.val k) →
      (∀ i' < i.val, GoodAt view places.val pv i') → UniqAmong view i.val →
      encode.verify.objlits.object_places_loop view places pv seen true i = ok r → r.2 = true →
      (∀ i', GoodAt view places.val pv i') ∧ UniqAmong view view.symbols.val.length ∧
      (∀ k, r.1.val[k]? = some true ↔ LitAmong view view.symbols.val.length k) := by
  intro seen i r hlen hseen hgood huniq hl
  unfold encode.verify.objlits.object_places_loop at hl
  let I : (alloc.vec.Vec Bool × Bool × Std.Usize) → Prop := fun x => x.2.1 = true →
    x.1.val.length = places.val.length ∧ (∀ k, x.1.val[k]? = some true ↔ LitAmong view x.2.2.val k) ∧
    (∀ i' < x.2.2.val, GoodAt view places.val pv i') ∧ UniqAmong view x.2.2.val
  let Q : (alloc.vec.Vec Bool × Bool) → Prop := fun y => y.2 = true →
    (∀ i', GoodAt view places.val pv i') ∧ UniqAmong view view.symbols.val.length ∧
    (∀ k, y.1.val[k]? = some true ↔ LitAmong view view.symbols.val.length k)
  refine BeamcProofs.Opt.Escape.loop_success (I := I) (Q := Q) _ ?_ ?_ (seen, true, i) r
    (fun _ => ⟨hlen, hseen, hgood, huniq⟩) hl
  · rintro ⟨sn, o, k⟩ ⟨sn1, ok2, k2⟩ hI hb
    simp only [I] at hI ⊢
    unfold encode.verify.objlits.object_places_loop.body at hb
    by_cases hk : k < alloc.vec.Vec.len view.symbols
    swap
    · simp only [hk, ↓reduceIte] at hb; cases Result.ok_injective hb
    simp only [hk, ↓reduceIte] at hb
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb
    simp only [↓reduceIte] at hb
    obtain ⟨hlen, hseen, hgood, huniq⟩ := hI rfl
    obtain ⟨s, hs, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have hsk := vidx hs
    obtain ⟨s1, hs1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨on, hon, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have hli := litIndexOf_of hs1 hon
    obtain ⟨⟨sq, oq⟩, hm, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have k1v := add1 hk1
    cases Result.ok_injective hb
    intro hok2
    try simp only at hok2 ⊢
    rw [k1v]
    cases on with
    | none =>
      cases Result.ok_injective hm
      refine ⟨hlen, fun k' => ?_, fun i' hi' => ?_, ?_⟩
      · rw [hseen k']
        constructor
        · rintro ⟨i', hi', rest⟩; exact ⟨i', by omega, rest⟩
        · rintro ⟨i', hi', s', n', hs', hl', hn'⟩
          by_cases e : i' = k.val
          · subst e; rw [hsk] at hs'; cases hs'
            cases litIndexOf_det hli hl'
          · exact ⟨i', by omega, s', n', hs', hl', hn'⟩
      · by_cases e : i' = k.val
        · subst e; intro s' n' hs' hl'; rw [hsk] at hs'; cases hs'
          cases litIndexOf_det hli hl'
        · exact hgood i' (by omega)
      · intro a b sa sb n' ha hb' hsa hsb hla hlb
        by_cases ea : a = k.val
        · subst ea; rw [hsk] at hsa; cases hsa; cases litIndexOf_det hli hla
        by_cases eb : b = k.val
        · subst eb; rw [hsk] at hsb; cases hsb; cases litIndexOf_det hli hlb
        exact huniq a b sa sb n' (by omega) (by omega) hsa hsb hla hlb
    | some n =>
      simp only at hm
      obtain ⟨li, hcast, hm⟩ := (bind_eq_ok _ _ _).mp hm
      have liv := cast_usize hcast
      obtain ⟨ok3, hok3, hm⟩ := (bind_eq_ok _ _ _).mp hm
      split at hm
      swap
      · cases Result.ok_injective hm; exact absurd hok2 (by simp_all)
      rename_i hok3t
      -- ok3 = true: li < |places|, not seen, local, size 0
      have facts : li.val < places.val.length ∧ sn.val[li.val]? = some false ∧ s.global = false ∧
          s.size = 0#u32 := by
        split at hok3
        · rename_i hlt
          obtain ⟨bs, hbs, hok3⟩ := (bind_eq_ok _ _ _).mp hok3
          have hbs' := vidx hbs
          split at hok3
          · cases Result.ok_injective hok3; simp at hok3t
          · rename_i hbf
            split at hok3
            · cases Result.ok_injective hok3; simp at hok3t
            · rename_i hg
              cases Result.ok_injective hok3
              simp only [decide_eq_true_eq] at hok3t
              refine ⟨by simpa [Slice.len] using hlt, ?_, by simpa using hg, hok3t⟩
              rw [hbs']; simpa using hbf
        · cases Result.ok_injective hok3; simp at hok3t
      obtain ⟨hlp, hnot, hglob, hsize⟩ := facts
      obtain ⟨⟨x0, back⟩, hbk, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨-, hset⟩ := vidx_mut hbk
      obtain ⟨o1, ho1, hm⟩ := (bind_eq_ok _ _ _).mp hm
      obtain ⟨o2, ho2, hm⟩ := (bind_eq_ok _ _ _).mp hm
      cases o1 with
      | none => cases Result.ok_injective hm; exact absurd hok2 (by simp)
      | some a =>
      cases o2 with
      | none => cases Result.ok_injective hm; exact absurd hok2 (by simp)
      | some b =>
      simp only at hm
      obtain ⟨ok4, hok4, hm⟩ := (bind_eq_ok _ _ _).mp hm
      cases Result.ok_injective hm
      subst hok2
      have hab := litat_eq_true hok4
      subst hab
      have ho2' : places.val[li.val]? = some (some a) := by
        rw [Slice.index_usize] at ho2
        split at ho2
        · simp at ho2
        · rename_i v hv; cases Result.ok_injective ho2; exact hv
      have hseenlen : sn.val.length = places.val.length := hlen
      refine ⟨by rw [hset]; simpa using hlen, fun k' => ?_, fun i' hi' => ?_, ?_⟩
      · rw [hset]
        by_cases e : k' = li.val
        · subst e
          rw [List.getElem?_set_self (by omega)]
          simp only [true_iff]
          exact ⟨k.val, by omega, s, n, hsk, hli, liv.symm⟩
        · rw [List.getElem?_set_ne (Ne.symm e), hseen k']
          constructor
          · rintro ⟨i', hi', rest⟩; exact ⟨i', by omega, rest⟩
          · rintro ⟨i', hi', s', n', hs', hl', hn'⟩
            by_cases ei : i' = k.val
            · subst ei; rw [hsk] at hs'; cases hs'
              cases litIndexOf_det hli hl'; exact absurd (by omega : k' = li.val) e
            · exact ⟨i', by omega, s', n', hs', hl', hn'⟩
      · by_cases e : i' = k.val
        · subst e; intro s' n' hs' hl'; rw [hsk] at hs'; cases hs'
          cases litIndexOf_det hli hl'
          exact ⟨hglob, hsize, a, by rw [← liv]; exact ho2', ho1⟩
        · exact hgood i' (by omega)
      · intro a' b' sa sb n' ha hb' hsa hsb hla hlb
        have notseen : ¬ LitAmong view k.val li.val := by
          intro h; have := (hseen li.val).mpr h; rw [hnot] at this; cases this
        by_cases ea : a' = k.val
        · subst ea; rw [hsk] at hsa; cases hsa; cases litIndexOf_det hli hla
          by_cases eb : b' = k.val
          · exact eb.symm
          · exact absurd ⟨b', by omega, sb, n, hsb, hlb, liv.symm⟩ notseen
        by_cases eb : b' = k.val
        · subst eb; rw [hsk] at hsb; cases hsb; cases litIndexOf_det hli hlb
          exact absurd ⟨a', by omega, sa, n, hsa, hla, liv.symm⟩ notseen
        exact huniq a' b' sa sb n' (by omega) (by omega) hsa hsb hla hlb
  · rintro ⟨sn, o, k⟩ ⟨sn1, ok2⟩ hI hb
    simp only [I, Q] at hI ⊢
    unfold encode.verify.objlits.object_places_loop.body at hb
    by_cases hk : k < alloc.vec.Vec.len view.symbols
    swap
    · simp only [hk, ↓reduceIte] at hb
      cases Result.ok_injective hb
      intro ho
      obtain ⟨-, hseen, hgood, huniq⟩ := hI ho
      have hk' : view.symbols.val.length ≤ k.val := by simpa using hk
      refine ⟨fun i' => ?_, fun a b sa sb n ha hb' => huniq a b sa sb n (by omega) (by omega),
        fun k' => ?_⟩
      · by_cases e : i' < k.val
        · exact hgood i' e
        · intro s' n' hs'; rw [List.getElem?_eq_none (by omega)] at hs'; cases hs'
      · rw [hseen k']
        constructor
        · rintro ⟨i, hi, s', n', hs', rest⟩
          exact ⟨i, (List.getElem?_eq_some_iff.mp hs').1, s', n', hs', rest⟩
        · rintro ⟨i, hi, rest⟩; exact ⟨i, by omega, rest⟩
    simp only [hk, ↓reduceIte] at hb
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb; intro h; cases h
    simp only [↓reduceIte] at hb
    obtain ⟨s, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨s1, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨on, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb


theorem object_places_spec {view : encode.CompiledProgram}
    {places : Slice (Option encode.verify.objlits.LitAt)} {pv : Std.U32} {seen : alloc.vec.Vec Bool}
    (h : encode.verify.objlits.object_places view places = ok (.Ok seen))
    (hpv : encode.verify.objlits.pure_offset view = ok (.Ok pv)) :
    (∀ i', GoodAt view places.val pv i') ∧ UniqAmong view view.symbols.val.length ∧
    (∀ k, seen.val[k]? = some true ↔ LitAmong view view.symbols.val.length k) := by
  unfold encode.verify.objlits.object_places at h
  rw [hpv] at h
  simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at h
  obtain ⟨seen0, hseen0, h⟩ := (bind_eq_ok _ _ _).mp h
  have e0 := resize_val _ rfl hseen0
  obtain ⟨x, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  rcases x with ⟨seen1, ok1⟩
  cases ok1
  · exfalso
    change (do
      let ce ← encode.verify.verr _
      ok (core.result.Result.Err ce)) = _ at h
    obtain ⟨ce, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · change ok (core.result.Result.Ok seen1) = _ at h
    cases Result.ok_injective h
    refine object_places_loop_spec seen0 0#usize (_, true) ?_ ?_ ?_ ?_ hl rfl
    · rw [e0]; simp [alloc.vec.Vec.new, List.resize, Slice.len]
    · intro k
      rw [e0]
      constructor
      · intro hk
        have hm := List.mem_of_getElem? hk
        unfold List.resize at hm
        simp only [ge_iff_le, Nat.zero_le, ↓reduceIte, List.mem_append, List.mem_replicate] at hm
        rcases hm with h1 | ⟨-, h1⟩
        · have := List.mem_of_mem_take h1; simp [alloc.vec.Vec.new] at this
        · cases h1
      · rintro ⟨i, hi, -⟩; simp at hi
    · intro i' hi'; simp at hi'
    · intro a b _ _ _ ha; simp at ha


/-! ## `references`: literal references resolve inside the object -/

/-- The literal number a name gives (`beamc_lit_n`), as the checks read it. -/
def nameLit (nm : String) : Result (Option Std.U32) := do
  let s1 ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref nm
  encode.verify.lits.literal_index s1

private theorem sidx {α} {v : Slice α} {i : Std.Usize} {x : α}
    (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  rw [Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i y hy; cases Result.ok_injective h; exact hy

/-- `referenced_defined` accepts a literal name only if its number is `seen`. -/
private theorem referenced_defined_true {nm : Str} {seen : Slice Bool}
    (h : encode.verify.objlits.referenced_defined nm seen = ok true) :
    ∀ n, encode.verify.lits.literal_index nm = ok (some n) → seen.val[n.val]? = some true := by
  intro n hn
  unfold encode.verify.objlits.referenced_defined at h
  rw [hn] at h
  simp only [bind_ok] at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have iv := cast_usize hi
  split at h
  · obtain ⟨i2, hi2, h⟩ := (bind_eq_ok _ _ _).mp h
    have i2v := cast_usize hi2
    have := sidx h
    rw [i2v] at this; exact this
  · cases Result.ok_injective h

/-- Every relocation of `rs` names, if a literal, a number `seen` holds. -/
abbrev RefsSeen (rs : List encode.Relocation) (seen : Slice Bool) (m : Nat) : Prop :=
  ∀ j < m, ∀ r n, rs[j]? = some r → nameLit r.symbol = ok (some n) → seen.val[n.val]? = some true

private theorem refs_loop2_spec {v : alloc.vec.Vec encode.Relocation} {seen : Slice Bool} {start : Bool} :
    ∀ r, encode.verify.objlits.references_loop2 v seen start 0#usize = ok r → r = true →
      start = true ∧ RefsSeen v.val seen v.val.length := by
  intro r hl
  unfold encode.verify.objlits.references_loop2 at hl
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x => x.1 = true → start = true ∧ RefsSeen v.val seen x.2.val)
    (Q := fun y => y = true → start = true ∧ RefsSeen v.val seen v.val.length) _ ?_ ?_ (start, 0#usize) r
    (fun h => ⟨h, fun j hj => by simp at hj⟩) hl
  · rintro ⟨o, k⟩ ⟨o2, k2⟩ hI hb
    simp only at hI ⊢
    unfold encode.verify.objlits.references_loop2.body at hb
    by_cases hk : k < alloc.vec.Vec.len v
    swap
    · simp only [hk, ↓reduceIte] at hb; cases Result.ok_injective hb
    simp only [hk, ↓reduceIte] at hb
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb
    simp only [↓reduceIte] at hb
    obtain ⟨hst, hR⟩ := hI rfl
    obtain ⟨rr, hrr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨s1, hs1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    intro h2; subst h2
    refine ⟨hst, fun j hj r n hr hn => ?_⟩
    rw [add1 hk1] at hj
    by_cases e : j = k.val
    · subst e
      rw [vidx hrr] at hr; cases hr
      unfold nameLit at hn; rw [hs1, bind_ok] at hn
      exact referenced_defined_true hok2 n hn
    · exact hR j (by omega) r n hr hn
  · rintro ⟨o, k⟩ y hI hb
    simp only at hI ⊢
    unfold encode.verify.objlits.references_loop2.body at hb
    by_cases hk : k < alloc.vec.Vec.len v
    · simp only [hk, ↓reduceIte] at hb
      cases o
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb; intro h; cases h
      simp only [↓reduceIte] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · simp only [hk, ↓reduceIte] at hb
      cases Result.ok_injective hb
      intro ho
      obtain ⟨hst, hR⟩ := hI ho
      have hk' : v.val.length ≤ k.val := by simpa using hk
      exact ⟨hst, fun j hj => hR j (by omega)⟩

private theorem refs_loop1_spec {view : encode.CompiledProgram} {seen : Slice Bool} {start : Bool} :
    ∀ r, encode.verify.objlits.references_loop1 view seen start 0#usize = ok r → r.2 = true →
      r.1 = view.relro_relocs ∧ start = true ∧ RefsSeen view.relocs.val seen view.relocs.val.length := by
  intro r hl
  unfold encode.verify.objlits.references_loop1 at hl
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x => x.1 = true → start = true ∧ RefsSeen view.relocs.val seen x.2.val)
    (Q := fun y => y.2 = true →
      y.1 = view.relro_relocs ∧ start = true ∧ RefsSeen view.relocs.val seen view.relocs.val.length)
    _ ?_ ?_ (start, 0#usize) r (fun h => ⟨h, fun j hj => by simp at hj⟩) hl
  · rintro ⟨o, k⟩ ⟨o2, k2⟩ hI hb
    simp only at hI ⊢
    unfold encode.verify.objlits.references_loop1.body at hb
    by_cases hk : k < alloc.vec.Vec.len view.relocs
    swap
    · simp only [hk, ↓reduceIte] at hb; cases Result.ok_injective hb
    simp only [hk, ↓reduceIte] at hb
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb
    simp only [↓reduceIte] at hb
    obtain ⟨hst, hR⟩ := hI rfl
    obtain ⟨rr, hrr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨s1, hs1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    intro h2; subst h2
    refine ⟨hst, fun j hj r n hr hn => ?_⟩
    rw [add1 hk1] at hj
    by_cases e : j = k.val
    · subst e
      rw [vidx hrr] at hr; cases hr
      unfold nameLit at hn; rw [hs1, bind_ok] at hn
      exact referenced_defined_true hok2 n hn
    · exact hR j (by omega) r n hr hn
  · rintro ⟨o, k⟩ y hI hb
    simp only at hI ⊢
    unfold encode.verify.objlits.references_loop1.body at hb
    by_cases hk : k < alloc.vec.Vec.len view.relocs
    · simp only [hk, ↓reduceIte] at hb
      cases o
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb; intro h; cases h
      simp only [↓reduceIte] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · simp only [hk, ↓reduceIte] at hb
      cases Result.ok_injective hb
      intro ho
      obtain ⟨hst, hR⟩ := hI ho
      have hk' : view.relocs.val.length ≤ k.val := by simpa using hk
      exact ⟨rfl, hst, fun j hj => hR j (by omega)⟩

/-- No name of `outside` (symbols the object references but does not define) is a literal or
literal-area name. -/
abbrev OutsideClean (outside : Slice String) (m : Nat) : Prop :=
  ∀ j < m, ∀ x s1, outside.val[j]? = some x →
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref x = ok s1 →
    encode.verify.objlits.literal_or_area s1 = ok false

private theorem refs_loop0_spec {outside : Slice String} :
    ∀ r, encode.verify.objlits.references_loop0 outside true 0#usize = ok r → r = true →
      OutsideClean outside outside.val.length := by
  intro r hl
  unfold encode.verify.objlits.references_loop0 at hl
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x => x.1 = true → OutsideClean outside x.2.val)
    (Q := fun y => y = true → OutsideClean outside outside.val.length) _ ?_ ?_ (true, 0#usize) r
    (fun _ j hj => by simp at hj) hl
  · rintro ⟨o, k⟩ ⟨o2, k2⟩ hI hb
    simp only at hI ⊢
    unfold encode.verify.objlits.references_loop0.body at hb
    by_cases hk : k < Slice.len outside
    swap
    · simp only [hk, ↓reduceIte] at hb; cases Result.ok_injective hb
    simp only [hk, ↓reduceIte] at hb
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb
    simp only [↓reduceIte] at hb
    have hR := hI rfl
    obtain ⟨x, hx, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨s1, hs1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨b, hbb, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    intro h2
    have bf : b = false := by simpa using h2
    subst bf
    intro j hj x' s1' hx' hs1'
    rw [add1 hk1] at hj
    by_cases e : j = k.val
    · subst e
      rw [sidx hx] at hx'; cases hx'
      rw [hs1] at hs1'; cases Result.ok_injective hs1'
      exact hbb
    · exact hR j (by omega) x' s1' hx' hs1'
  · rintro ⟨o, k⟩ y hI hb
    simp only at hI ⊢
    unfold encode.verify.objlits.references_loop0.body at hb
    by_cases hk : k < Slice.len outside
    · simp only [hk, ↓reduceIte] at hb
      cases o
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb; cases Result.ok_injective hb; intro h; cases h
      simp only [↓reduceIte] at hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · simp only [hk, ↓reduceIte] at hb
      cases Result.ok_injective hb
      intro ho
      have hk' : outside.val.length ≤ k.val := by simpa [Slice.len] using hk
      intro j hj; exact hI ho j (by omega)

theorem references_spec {view : encode.CompiledProgram} {outside : Slice String} {seen : Slice Bool}
    (h : encode.verify.objlits.references view outside seen = ok (.Ok ())) :
    OutsideClean outside outside.val.length ∧
    RefsSeen view.relocs.val seen view.relocs.val.length ∧
    RefsSeen view.relro_relocs.val seen view.relro_relocs.val.length := by
  unfold encode.verify.objlits.references at h
  obtain ⟨ok1, h0, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨v, ok2⟩, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok3, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok3
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ce, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨hst2, R2⟩ := refs_loop2_spec _ h2 rfl
  subst hst2
  obtain ⟨hv, hst1, R1⟩ := refs_loop1_spec _ h1 rfl
  subst hst1
  simp only at hv
  subst hv
  exact ⟨refs_loop0_spec _ h0 rfl, R1, R2⟩

theorem check_object_places {snap : encode.verify.objlits.LitSnapshot} {view : encode.CompiledProgram}
    {outside : Slice String}
    (hc : encode.verify.objlits.check snap view outside = ok (.Ok ())) :
    ∃ seen, encode.verify.objlits.object_places view (alloc.vec.Vec.deref snap.places) =
      ok (.Ok seen) ∧
      encode.verify.objlits.references view outside (alloc.vec.Vec.deref seen) = ok (.Ok ()) ∧
      encode.verify.objlits.refs_defined view (alloc.vec.Vec.deref snap.refs)
        (alloc.vec.Vec.len snap.places) = ok (.Ok ()) := by
  unfold encode.verify.objlits.check at hc
  obtain ⟨q0, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
  cases q0 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hc
  obtain ⟨q1, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
  cases q1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
  | Ok dv =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hc
  split at hc
  · obtain ⟨ce, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
    cases Result.ok_injective hc
  split at hc
  · obtain ⟨ce, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
    cases Result.ok_injective hc
  obtain ⟨b1, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
  split at hc
  swap
  · obtain ⟨ce, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
    cases Result.ok_injective hc
  obtain ⟨b2, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
  split at hc
  swap
  · obtain ⟨ce, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
    cases Result.ok_injective hc
  obtain ⟨r2, hr2, hc⟩ := (bind_eq_ok _ _ _).mp hc
  cases r2 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
  | Ok seen =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hc
    obtain ⟨r3, hr3, hc⟩ := (bind_eq_ok _ _ _).mp hc
    cases r3 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
    | Ok u =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hc
      cases u
      exact ⟨seen, hr2, hr3, hc⟩


theorem image_places_pure {img : encode.CompiledProgram}
    {places : alloc.vec.Vec (Option encode.verify.objlits.LitAt)}
    (h : encode.verify.objlits.image_places img = ok (.Ok places)) :
    ∃ pi, encode.verify.objlits.pure_offset img = ok (.Ok pi) := by
  unfold encode.verify.objlits.image_places at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Ok pi => exact ⟨pi, hr⟩
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem object_places_pure {view : encode.CompiledProgram}
    {places : Slice (Option encode.verify.objlits.LitAt)} {seen : alloc.vec.Vec Bool}
    (h : encode.verify.objlits.object_places view places = ok (.Ok seen)) :
    ∃ pv, encode.verify.objlits.pure_offset view = ok (.Ok pv) := by
  unfold encode.verify.objlits.object_places at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Ok pv => exact ⟨pv, hr⟩
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

/-- **The literal references** (review B 12-19 P2, Fable P2-2): every relocation of the view
(`.text` and `.data.rel.ro`) that names a literal symbol names one the view defines, and no name the
object leaves outside is a literal or literal-area name. So the linker binds every literal
reference to this object's own symbol, whose place `objlits_places` gives. -/
theorem objlits_references {snap : encode.verify.objlits.LitSnapshot} {view : encode.CompiledProgram}
    {outside : Slice String}
    (hc : encode.verify.objlits.check snap view outside = ok (.Ok ())) :
    OutsideClean outside outside.val.length ∧
    ∀ r ∈ view.relocs.val ++ view.relro_relocs.val, ∀ n, nameLit r.symbol = ok (some n) →
      LitAmong view view.symbols.val.length n.val := by
  obtain ⟨seen, hseen, href, -⟩ := check_object_places hc
  obtain ⟨pv, hpv⟩ := object_places_pure hseen
  obtain ⟨-, -, hS⟩ := object_places_spec hseen hpv
  obtain ⟨hout, R1, R2⟩ := references_spec href
  refine ⟨hout, fun r hr n hn => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    exact (hS n.val).mp (by simpa [alloc.vec.Vec.deref] using R1 j hj' r n hj hn)
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
    have hj' := (List.getElem?_eq_some_iff.mp hj).1
    exact (hS n.val).mp (by simpa [alloc.vec.Vec.deref] using R2 j hj' r n hj hn)

/-- **The literal areas**: the view's decoded literal areas are the image's (the snapshot's),
with the same header size and literal `.bss` size. -/
theorem objlits_areas {img view : encode.CompiledProgram}
    {snap : encode.verify.objlits.LitSnapshot} {outside : Slice String}
    (hs : encode.verify.objlits.snapshot img = ok (.Ok snap))
    (hc : encode.verify.objlits.check snap view outside = ok (.Ok ())) :
    ∃ di dv, encode.verify.lits.decode_areas img = ok (.Ok di) ∧
      encode.verify.lits.decode_areas view = ok (.Ok dv) ∧
      encode.verify.lits.same_areas dv.areas di.areas = ok true ∧
      dv.header_size = di.header_size ∧ view.literal_bss_size = img.literal_bss_size := by
  -- the snapshot: `decode_areas img = Ok di`, `snap` built from `di`
  unfold encode.verify.objlits.snapshot at hs
  obtain ⟨r0, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases r0 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hs
  obtain ⟨r1, h1, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
  | Ok di =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hs
  obtain ⟨b, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    obtain ⟨ce, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
    cases Result.ok_injective hs
  | true =>
  simp only [↓reduceIte] at hs
  obtain ⟨r2, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases r2 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hs
  | Ok places =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hs
  obtain ⟨refs, -, hs⟩ := (bind_eq_ok _ _ _).mp hs
  cases Result.ok_injective hs
  -- the check on the view
  unfold encode.verify.objlits.check at hc
  obtain ⟨q0, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
  cases q0 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
  | Ok _ =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hc
  obtain ⟨q1, h2, hc⟩ := (bind_eq_ok _ _ _).mp hc
  cases q1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hc
  | Ok dv =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at hc
  by_cases e1 : dv.header_size = di.header_size
  swap
  · have : (dv.header_size != di.header_size) = true := by simpa using e1
    simp only [this, ↓reduceIte] at hc
    obtain ⟨ce, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
    cases Result.ok_injective hc
  have : (dv.header_size != di.header_size) = false := by simpa using e1
  simp only [this, Bool.false_eq_true, ↓reduceIte] at hc
  by_cases e2 : view.literal_bss_size = img.literal_bss_size
  swap
  · have : (view.literal_bss_size != img.literal_bss_size) = true := by simpa using e2
    simp only [this, ↓reduceIte] at hc
    obtain ⟨ce, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
    cases Result.ok_injective hc
  have : (view.literal_bss_size != img.literal_bss_size) = false := by simpa using e2
  simp only [this, Bool.false_eq_true, ↓reduceIte] at hc
  obtain ⟨b1, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨ce, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
    cases Result.ok_injective hc
  | true =>
  simp only [↓reduceIte] at hc
  obtain ⟨b2, h3, hc⟩ := (bind_eq_ok _ _ _).mp hc
  cases b2 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨ce, -, hc⟩ := (bind_eq_ok _ _ _).mp hc
    cases Result.ok_injective hc
  | true => exact ⟨di, dv, h1, h2, h3, e1, e2⟩

/-- **The literal symbols**: with `pi` / `pv` the offsets of `beamc_pure_literals` in the image and
the view, every literal symbol `s` of the view is local, has size 0, is the only symbol of the view
with its number, and the image has a symbol `t` of the same number at the same relative place. -/
theorem objlits_places {img view : encode.CompiledProgram}
    {snap : encode.verify.objlits.LitSnapshot} {outside : Slice String}
    (hs : encode.verify.objlits.snapshot img = ok (.Ok snap))
    (hc : encode.verify.objlits.check snap view outside = ok (.Ok ())) :
    ∃ pi pv, encode.verify.objlits.pure_offset img = ok (.Ok pi) ∧
    encode.verify.objlits.pure_offset view = ok (.Ok pv) ∧
    ∀ (i : Nat) s n, view.symbols.val[i]? = some s → litIndexOf s = ok (some n) →
      s.global = false ∧ s.size = 0#u32 ∧
      (∀ (j : Nat) s', view.symbols.val[j]? = some s' → litIndexOf s' = ok (some n) → j = i) ∧
      ∃ t a, t ∈ img.symbols.val ∧ litIndexOf t = ok (some n) ∧
        encode.verify.objlits.place_of t pi = ok (some a) ∧
        encode.verify.objlits.place_of s pv = ok (some a) := by
  obtain ⟨seen, hseen, -, -⟩ := check_object_places hc
  obtain ⟨pv, hpv⟩ := object_places_pure hseen
  obtain ⟨pi, hpi⟩ := image_places_pure (snapshot_places hs)
  refine ⟨pi, pv, hpi, hpv, ?_⟩
  intro i s n hsym hn
  obtain ⟨good, uniq, -⟩ := object_places_spec hseen hpv
  obtain ⟨hg, hz, a, hpa, hpl⟩ := good i s n hsym hn
  have P := image_places_spec (snapshot_places hs) hpi
  obtain ⟨t, ht, n', hn', hlt, hpt⟩ := P n.val a (by simpa [alloc.vec.Vec.deref] using hpa)
  have : n' = n := by
    rcases n' with ⟨b1⟩; rcases n with ⟨b2⟩
    have e : b1.toNat = b2.toNat := hn'
    rw [BitVec.eq_of_toNat_eq e]
  subst this
  refine ⟨hg, hz, fun j s' hs' hn2 => ?_, t, a, ht, hlt, hpt, hpl⟩
  have hi : i < view.symbols.val.length := (List.getElem?_eq_some_iff.mp hsym).1
  have hj : j < view.symbols.val.length := (List.getElem?_eq_some_iff.mp hs').1
  exact (uniq i j s s' n' hi hj hsym hs' hn hn2).symm

/-! ## `refs`: every literal name core's code relocations carry is defined in the object -/

theorem image_refs_spec {img : encode.CompiledProgram} {refs : alloc.vec.Vec String}
    (h : encode.verify.objlits.image_refs img = ok refs) :
    ∀ r ∈ img.relocs.val, ∀ n, nameLit r.symbol = ok (some n) → r.symbol ∈ refs.val := by
  unfold encode.verify.objlits.image_refs encode.verify.objlits.image_refs_loop at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : alloc.vec.Vec String × Std.Usize => ∀ j < x.2.val, ∀ r,
      img.relocs.val[j]? = some r → ∀ n, nameLit r.symbol = ok (some n) → r.symbol ∈ x.1.val)
    (Q := fun y : alloc.vec.Vec String => ∀ r ∈ img.relocs.val, ∀ n,
      nameLit r.symbol = ok (some n) → r.symbol ∈ y.val)
    _ ?_ ?_ (alloc.vec.Vec.new String, 0#usize) refs (fun j hj => by simp at hj) h
  · rintro ⟨rs, k⟩ ⟨rs2, k2⟩ hI hb
    try dsimp only at *
    unfold encode.verify.objlits.image_refs_loop.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt
    obtain ⟨r, hr, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨s1, hs1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨o, ho, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨rs1, hrs1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    have e := Result.ok_injective hb
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    subst e1 e2
    have grow : ∀ x ∈ rs.val, x ∈ rs1.val := by
      intro x hx
      split at hrs1
      · obtain ⟨c, -, hp⟩ := (bind_eq_ok _ _ _).mp hrs1
        rw [BeamcProofs.Ssa.push_ok _ _ _ hp]; exact List.mem_append_left _ hx
      · cases Result.ok_injective hrs1; exact hx
    intro j hj r' hr' n hn
    rw [BeamcProofs.Ssa.add1_ok _ _ hk1] at hj
    by_cases e : j = k.val
    · subst e
      rw [vidx hr] at hr'; cases hr'
      have hn' := hn
      unfold nameLit at hn'
      rw [hs1, bind_ok, ho] at hn'
      cases Result.ok_injective hn'
      simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at hrs1
      obtain ⟨c, hc, hp⟩ := (bind_eq_ok _ _ _).mp hrs1
      have hc' : c = r.symbol := (Result.ok_injective hc).symm
      subst hc'
      rw [BeamcProofs.Ssa.push_ok _ _ _ hp]; simp
    · exact grow _ (hI j (by omega) r' hr' n hn)
  · rintro ⟨rs, k⟩ y hI hb
    try dsimp only at *
    unfold encode.verify.objlits.image_refs_loop.body at hb
    try simp only [] at hb
    split at hb
    · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
      cases Result.ok_injective hb
    · rename_i hlt
      cases Result.ok_injective hb
      intro r hr n hn
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
      have := (List.getElem?_eq_some_iff.mp hj).1
      have : img.relocs.val.length ≤ k.val := by simpa [alloc.vec.Vec.len] using hlt
      exact hI j (by omega) r hj n hn

theorem ref_defined_true {view : encode.CompiledProgram} {ats : Slice Std.Usize} {nm : String}
    (h : encode.verify.objlits.ref_defined view ats nm = ok true) :
    ∃ s ∈ view.symbols.val, s.name = nm := by
  unfold encode.verify.objlits.ref_defined at h
  obtain ⟨s1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | none => cases Result.ok_injective h
  | some n =>
  simp only at h
  obtain ⟨li, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h; swap; · cases Result.ok_injective h
  obtain ⟨i1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h; swap; · cases Result.ok_injective h
  obtain ⟨i2, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ds, hds, h⟩ := (bind_eq_ok _ _ _).mp h
  refine ⟨ds, List.mem_of_getElem? (vidx hds), ?_⟩
  simpa [alloc.string.String.Insts.CoreCmpPartialEqString.eq] using h

private theorem refs_loop0_syms {view : encode.CompiledProgram} {bound : Std.Usize}
    {ats : alloc.vec.Vec Std.Usize} {y : _}
    (h : encode.verify.objlits.refs_defined_loop0 view bound ats 0#usize = ok y) :
    y.2.2.2.2.2.2.2.2.2.1 = view.symbols := by
  unfold encode.verify.objlits.refs_defined_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success (I := fun _ => True)
    (Q := fun y => y.2.2.2.2.2.2.2.2.2.1 = view.symbols)
    _ (fun _ _ _ _ => trivial) ?_ (ats, 0#usize) y trivial h
  rintro ⟨a, k⟩ y' - hb
  try dsimp only at *
  unfold encode.verify.objlits.refs_defined_loop0.body at hb
  try simp only [] at hb
  split at hb
  · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
  · cases Result.ok_injective hb; rfl

theorem refs_defined_spec {view : encode.CompiledProgram} {refs : Slice String} {bound : Std.Usize}
    (h : encode.verify.objlits.refs_defined view refs bound = ok (.Ok ())) :
    ∀ nm ∈ refs.val, ∃ s ∈ view.symbols.val, s.name = nm := by
  unfold encode.verify.objlits.refs_defined at h
  obtain ⟨ats, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨t, v, v1, v2, v3, v4, v5, i, v6, v7, v8, v9, v10, v11, v12, v13, at1⟩, h0, h⟩ :=
    (bind_eq_ok _ _ _).mp h
  have e7 : v7 = view.symbols := refs_loop0_syms h0
  subst e7
  try dsimp only at h
  obtain ⟨ok1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ok1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ce, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  | true =>
  unfold encode.verify.objlits.refs_defined_loop1 at h1
  have L := BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Bool × Std.Usize => x.1 = true → ∀ j < x.2.val, ∀ nm, refs.val[j]? = some nm →
      ∃ s ∈ view.symbols.val, s.name = nm)
    (Q := fun y : Bool => y = true → ∀ nm ∈ refs.val, ∃ s ∈ view.symbols.val, s.name = nm)
    _ ?_ ?_ (true, 0#usize) true (fun _ j hj => by simp at hj) h1
  · exact L rfl
  · rintro ⟨o, k⟩ ⟨o2, k2⟩ hI hb
    try dsimp only at *
    unfold encode.verify.objlits.refs_defined_loop1.body at hb
    try simp only [] at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho
    obtain ⟨s1, hs1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨ok2, hok2, hb⟩ := (bind_eq_ok _ _ _).mp hb
    obtain ⟨k1, hk1, hb⟩ := (bind_eq_ok _ _ _).mp hb
    cases Result.ok_injective hb
    intro h2 j hj nm hnm
    rw [BeamcProofs.Ssa.add1_ok _ _ hk1] at hj
    by_cases e : j = k.val
    · subst e
      rw [sidx hs1] at hnm; cases hnm
      subst h2
      exact ref_defined_true hok2
    · exact hI ho j (by omega) nm hnm
  · rintro ⟨o, k⟩ y hI hb
    try dsimp only at *
    unfold encode.verify.objlits.refs_defined_loop1.body at hb
    try simp only [] at hb
    split at hb
    · split at hb
      · obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        obtain ⟨_, -, hb⟩ := (bind_eq_ok _ _ _).mp hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; intro h; simp_all
    · rename_i hlt
      cases Result.ok_injective hb
      intro ht nm hnm
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hnm
      have := (List.getElem?_eq_some_iff.mp hj).1
      have : refs.val.length ≤ k.val := by simpa using hlt
      exact hI ht j (by omega) nm hj

/-- **Referenced literal symbols are defined** (LIT-VALUE-FROM-VERIFY's `defined`): every literal
name a relocation of core's code carries is the name of a symbol the written object defines. The
driver prunes only literal symbols no relocation names, so the check refuses no real object. -/
theorem objlits_refs_defined {img view : encode.CompiledProgram}
    {snap : encode.verify.objlits.LitSnapshot} {outside : Slice String}
    (hs : encode.verify.objlits.snapshot img = ok (.Ok snap))
    (hc : encode.verify.objlits.check snap view outside = ok (.Ok ())) :
    ∀ r ∈ img.relocs.val, ∀ n, nameLit r.symbol = ok (some n) →
      ∃ s ∈ view.symbols.val, s.name = r.symbol := by
  intro r hr n hn
  obtain ⟨-, -, -, hd⟩ := check_object_places hc
  exact refs_defined_spec hd r.symbol
    (by simpa [alloc.vec.Vec.deref] using image_refs_spec (snapshot_refs hs) r hr n hn)

end BeamcProofs.EncodeVerify.ObjLits
