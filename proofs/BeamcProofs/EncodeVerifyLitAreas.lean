/-
LIT-VALUE-FROM-VERIFY (1): the literal areas the checks decode (B3, #1980).

What `litWordRepr_of_view` needs of `encode::verify::lits::decode_areas` and of the object check's
`area_symbols` (`encode::verify::objlits`): the read-only area is the first symbol named
`beamc_pure_literals`, a `.rodata` symbol (`decode_areas_pure`); both decoded areas have fewer
than `2 ^ 29` words (their sizes are `u32` byte counts: `decode_areas_bounds`); two areas
`same_areas` accepts are equal (`same_areas_eq`); and in an object the check accepts, every
symbol named `beamc_literal_storage` is at `.bss` offset 0, and there is one when the literal
`.bss` is not empty (`objlits_storage`).
-/
import BeamcCore.Verify.Funs
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.Ssa.VerifyCommon

open Aeneas Aeneas.Std Result ControlFlow

set_option linter.unusedSimpArgs false

namespace BeamcProofs.EncodeVerify.LitAreas

open BeamcCore.Verify BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok vidx_ok sidx_ok push_ok add1_ok)

theorem uadd_val {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  rw [h] at e; simp at e; exact e.2.1

/-! ## Names -/

theorem str_eq {s : String} {t : Str} {r : Bool}
    (h : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s t = ok r) :
    (r = true ↔ beamc_core.utf8Bytes s = t.val) := by
  unfold alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq at h
  cases Result.ok_injective h
  simp

/-- `find out name`: the first symbol whose name's bytes are `name`. -/
theorem find_spec {out : encode.CompiledProgram} {nm : Str} {i : Std.Usize}
    (h : encode.verify.lits.find out nm = ok (some i)) :
    ∃ s, out.symbols.val[i.val]? = some s ∧ beamc_core.utf8Bytes s.name = nm.val ∧
      ∀ j < i.val, ∀ s', out.symbols.val[j]? = some s' → beamc_core.utf8Bytes s'.name ≠ nm.val := by
  unfold encode.verify.lits.find at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨found, hf, h⟩ := h
  split at h
  · cases Result.ok_injective h
  rename_i hne
  cases Result.ok_injective h
  unfold encode.verify.lits.find_loop at hf
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Std.Usize × Std.Usize =>
      (x.1 = core.num.Usize.MAX → ∀ j < x.2.val, ∀ s', out.symbols.val[j]? = some s' →
        beamc_core.utf8Bytes s'.name ≠ nm.val) ∧
      (x.1 ≠ core.num.Usize.MAX → ∃ s, out.symbols.val[x.1.val]? = some s ∧
        beamc_core.utf8Bytes s.name = nm.val ∧
        ∀ j < x.1.val, ∀ s', out.symbols.val[j]? = some s' → beamc_core.utf8Bytes s'.name ≠ nm.val))
    (Q := fun y : Std.Usize => y ≠ core.num.Usize.MAX → ∃ s, out.symbols.val[y.val]? = some s ∧
        beamc_core.utf8Bytes s.name = nm.val ∧
        ∀ j < y.val, ∀ s', out.symbols.val[j]? = some s' → beamc_core.utf8Bytes s'.name ≠ nm.val)
    _ ?_ ?_ (core.num.Usize.MAX, 0#usize) i
    ⟨fun _ j hj => by simp at hj, fun h => absurd rfl h⟩ hf hne
  · rintro ⟨f, i⟩ ⟨f2, i2⟩ ⟨h1, h2⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.find_loop.body at hb
    try dsimp only at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt hmax
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨ds, hds, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨bb, hbb, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨f1, hf1, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i1, hi1, hb⟩ := hb
    cases Result.ok_injective hb
    obtain ⟨hil, hdse⟩ := vidx_ok _ _ _ hds
    have eb := str_eq hbb
    have ei1 := add1_ok _ _ hi1
    have hsi : out.symbols.val[i.val]? = some ds := by rw [hdse]; exact List.getElem?_eq_getElem hil
    have prev := h1 hmax
    split at hf1
    · rename_i hbt
      cases Result.ok_injective hf1
      refine ⟨fun e => ?_, fun _ => ⟨ds, hsi, eb.mp hbt, prev⟩⟩
      exfalso
      have : i.val = core.num.Usize.MAX.val := by rw [e]
      have : i.val < Usize.max := by
        have := out.symbols.property; simp [alloc.vec.Vec.len] at hlt; omega
      simp_all [core.num.Usize.MAX]
    · rename_i hbf
      cases Result.ok_injective hf1
      refine ⟨fun _ j hj s' hs' => ?_, fun e => absurd hmax e⟩
      rw [ei1] at hj
      by_cases e : j = i.val
      · subst e; rw [hsi] at hs'; cases hs'; exact fun h => hbf (eb.mpr h)
      · exact prev j (by omega) s' hs'
  · rintro ⟨f, i⟩ y ⟨h1, h2⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.find_loop.body at hb
    try dsimp only at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; exact h2
    · cases Result.ok_injective hb; exact h2


/-! ## `same_areas` -/

theorem word_eq_true {a b : encode.verify.lits.Word} {r : Bool}
    (h : encode.verify.lits.Word.Insts.CoreCmpPartialEqWord.eq a b = ok r) (hr : r = true) : a = b := by
  subst hr
  rcases a with ⟨u⟩ | ⟨⟨ra, oa⟩⟩ <;> rcases b with ⟨u'⟩ | ⟨⟨rb, ob⟩⟩ <;>
    simp [encode.verify.lits.Word.Insts.CoreCmpPartialEqWord.eq, encode.verify.lits.Word.read_discriminant,
      encode.verify.lits.Place.Insts.CoreCmpPartialEqPlace.eq, core.cmp.impls.PartialEqU64.eq,
      lift] at h ⊢ <;>
    (try split at h) <;> simp_all

theorem same_loop0 {v v1 : alloc.vec.Vec Std.U64} {ok0 r : Bool}
    (h : encode.verify.lits.same_areas_loop0 v v1 ok0 0#usize = ok r) :
    r = true → ok0 = true ∧ ∀ j < v.val.length, v.val[j]? = v1.val[j]? := by
  unfold encode.verify.lits.same_areas_loop0 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Bool × Std.Usize => x.1 = true → ok0 = true ∧ ∀ j < x.2.val, v.val[j]? = v1.val[j]?)
    (Q := fun y : Bool => y = true → ok0 = true ∧ ∀ j < v.val.length, v.val[j]? = v1.val[j]?)
    _ ?_ ?_ (ok0, 0#usize) r (fun h0 => ⟨h0, fun j hj => by simp at hj⟩) h
  · rintro ⟨o, i⟩ ⟨o2, i2⟩ hI hb
    try dsimp only at *
    unfold encode.verify.lits.same_areas_loop0.body at hb
    try dsimp only at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨x, hx, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨y, hy, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i1, hi1, hb⟩ := hb
    cases Result.ok_injective hb
    obtain ⟨hxl, ex⟩ := vidx_ok _ _ _ hx
    obtain ⟨hyl, ey⟩ := vidx_ok _ _ _ hy
    intro ht
    refine ⟨(hI ho).1, fun j hj => ?_⟩
    rw [add1_ok _ _ hi1] at hj
    by_cases e : j = i.val
    · subst e
      rw [List.getElem?_eq_getElem hxl, List.getElem?_eq_getElem hyl, ← ex, ← ey]
      simpa using ht
    · exact (hI ho).2 j (by omega)
  · rintro ⟨o, i⟩ y hI hb
    try dsimp only at *
    unfold encode.verify.lits.same_areas_loop0.body at hb
    try dsimp only at hb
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
      refine ⟨(hI ht).1, fun j hj => (hI ht).2 j ?_⟩
      have : v.val.length ≤ i.val := by simpa [alloc.vec.Vec.len] using hlt
      omega

theorem same_loop1 {v v1 : alloc.vec.Vec encode.verify.lits.Word} {ok0 r : Bool}
    (h : encode.verify.lits.same_areas_loop1 v v1 ok0 0#usize = ok r) :
    r = true → ok0 = true ∧ ∀ j < v.val.length, v.val[j]? = v1.val[j]? := by
  unfold encode.verify.lits.same_areas_loop1 at h
  refine BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Bool × Std.Usize => x.1 = true → ok0 = true ∧ ∀ j < x.2.val, v.val[j]? = v1.val[j]?)
    (Q := fun y : Bool => y = true → ok0 = true ∧ ∀ j < v.val.length, v.val[j]? = v1.val[j]?)
    _ ?_ ?_ (ok0, 0#usize) r (fun h0 => ⟨h0, fun j hj => by simp at hj⟩) h
  · rintro ⟨o, i⟩ ⟨o2, i2⟩ hI hb
    try dsimp only at *
    unfold encode.verify.lits.same_areas_loop1.body at hb
    try dsimp only at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨x, hx, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨y, hy, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨o3, ho3, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i1, hi1, hb⟩ := hb
    cases Result.ok_injective hb
    obtain ⟨hxl, ex⟩ := vidx_ok _ _ _ hx
    obtain ⟨hyl, ey⟩ := vidx_ok _ _ _ hy
    intro ht
    refine ⟨(hI ho).1, fun j hj => ?_⟩
    rw [add1_ok _ _ hi1] at hj
    by_cases e : j = i.val
    · subst e
      rw [List.getElem?_eq_getElem hxl, List.getElem?_eq_getElem hyl, ← ex, ← ey,
        word_eq_true ho3 ht]
    · exact (hI ho).2 j (by omega)
  · rintro ⟨o, i⟩ y hI hb
    try dsimp only at *
    unfold encode.verify.lits.same_areas_loop1.body at hb
    try dsimp only at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; intro h; simp_all
    · rename_i hlt
      cases Result.ok_injective hb
      intro ht
      refine ⟨(hI ht).1, fun j hj => (hI ht).2 j ?_⟩
      have : v.val.length ≤ i.val := by simpa [alloc.vec.Vec.len] using hlt
      omega

/-- Areas `same_areas` accepts are equal. -/
theorem same_areas_eq {a b : encode.verify.lits.Areas}
    (h : encode.verify.lits.same_areas a b = ok true) :
    a.ro.val = b.ro.val ∧ a.storage.val = b.storage.val := by
  unfold encode.verify.lits.same_areas at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok1, h1, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ok2, h2, h⟩ := h
  obtain ⟨h2t, e2⟩ := same_loop1 h rfl
  obtain ⟨h1t, e1⟩ := same_loop0 h2 h2t
  subst h1t
  split at h1
  · rename_i hl
    have e := Result.ok_injective h1
    simp only [decide_eq_true_eq] at e
    have hl' : a.ro.val.length = b.ro.val.length := by
      have := congrArg (fun x : Std.Usize => x.val) hl; simpa [alloc.vec.Vec.len] using this
    have hs' : a.storage.val.length = b.storage.val.length := by
      have := congrArg (fun x : Std.Usize => x.val) e; simpa [alloc.vec.Vec.len] using this
    refine ⟨List.ext_getElem? fun j => ?_, List.ext_getElem? fun j => ?_⟩
    · by_cases hj : j < a.ro.val.length
      · exact e1 j hj
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · by_cases hj : j < a.storage.val.length
      · exact e2 j hj
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · cases Result.ok_injective h1


/-! ## Area sizes -/

theorem err_ne {msg : Str} {α} {x : α}
    (h : (do let ce ← encode.verify.verr msg; ok (core.result.Result.Err ce)) =
      ok (core.result.Result.Ok x)) : False := by
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  cases Result.ok_injective h

theorem sec_ne {a b : encode.SymSection} {r : Bool}
    (h : core.cmp.PartialEq.ne.trait_default encode.SymSection.Insts.CoreCmpPartialEqSymSection a b = ok r) :
    (r = false ↔ a = b) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  simp only [encode.SymSection.Insts.CoreCmpPartialEqSymSection,
    encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq] at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨x, hx, h⟩ := h
  cases Result.ok_injective hx
  cases Result.ok_injective h
  cases a <;> cases b <;> simp [encode.SymSection.read_discriminant]

theorem cast_u32_usize {n : Std.U32} {li : Std.Usize}
    (h : lift (UScalar.cast .Usize n) = ok li) : li.val = n.val := by
  have := Result.ok_injective h
  rw [← this]; exact BeamcProofs.Ssa.cast_usize n

/-- `ro_words` reads at most `len / 8` words. -/
theorem ro_words_len {b : Slice Std.U8} {base len : Std.Usize} {ro : alloc.vec.Vec Std.U64}
    (h : encode.verify.lits.ro_words b base len = ok (.Ok ro)) : ro.val.length ≤ len.val / 8 := by
  unfold encode.verify.lits.ro_words at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨ro1, ok1⟩, hl, h⟩ := h
  change (if ok1 = true then _ else _) = _ at h
  split at h
  swap; · exact (err_ne h).elim
  cases Result.ok_injective h
  unfold encode.verify.lits.ro_words_loop at hl
  have := BeamcProofs.Opt.Escape.loop_success
    (I := fun x : alloc.vec.Vec Std.U64 × Bool × Std.Usize =>
      x.1.val.length * 8 ≤ x.2.2.val ∧ x.2.2.val ≤ len.val)
    (Q := fun y : alloc.vec.Vec Std.U64 × Bool => y.1.val.length ≤ len.val / 8) _ ?_ ?_ _ _
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ hl
  · exact this
  · rintro ⟨r0, o, k⟩ ⟨r2, o2, k2⟩ ⟨h1, h2⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.ro_words_loop.body at hb
    try dsimp only at hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i, hi, hb⟩ := hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hle ho
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨o', -, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨ro2, ok2⟩, hr, hb⟩ := hb
    have e := Result.ok_injective hb
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    subst e1; subst e3
    have ei := uadd_val hi
    have hle' : i.val ≤ len.val := hle
    have : ro2.val.length ≤ r0.val.length + 1 := by
      cases o' with
      | none => simp at hr; obtain ⟨rfl, -⟩ := hr; omega
      | some v =>
        simp only at hr
        replace hr := (bind_eq_ok _ _ _).mp hr; obtain ⟨r3, hr3, hr⟩ := hr
        cases Result.ok_injective hr
        rw [push_ok _ _ _ hr3]; simp
    refine ⟨?_, hle'⟩
    simp at ei; omega
  · rintro ⟨r0, o, k⟩ y ⟨h1, h2⟩ hb
    try dsimp only at *
    unfold encode.verify.lits.ro_words_loop.body at hb
    try dsimp only at hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i, hi, hb⟩ := hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb; show r0.val.length ≤ len.val / 8; omega
    · cases Result.ok_injective hb; show r0.val.length ≤ len.val / 8; omega


/-- One step of `unpack` pushes at most one word. -/
theorem unpack_step2 {b : Slice Std.U8} {out out1 : alloc.vec.Vec encode.verify.lits.Word}
    {p1 p2 : Std.Usize} {bitmap1 : Std.U64} {i : Std.Usize} {bad1 bad2 : Bool}
    (h : (if bad1 = true then ok (out, p1, bad1) else do
          let i1 ← bitmap1 >>> i
          let i2 ← lift (i1 &&& 1#u64)
          if i2 = 1#u64 then do
            let o ← encode.verify.rd32 b p1
            let (out2, bad3) ← match o with
              | none => ok (out, true)
              | some v => do
                let i3 ← lift (v &&& abi_names.tables.PACKED_LITERAL_READONLY)
                let i4 ← lift (~~~ abi_names.tables.PACKED_LITERAL_READONLY)
                let i5 ← lift (v &&& i4)
                let out3 ← alloc.vec.Vec.push out (encode.verify.lits.Word.Ref
                  { readonly := (i3 != 0#u32), offset := i5 })
                ok (out3, bad1)
            let p3 ← p1 + 4#usize
            ok (out2, p3, bad3)
          else do
            let o ← encode.verify.lits.rd64 b p1
            let (out2, bad3) ← match o with
              | none => ok (out, true)
              | some v => do
                let out3 ← alloc.vec.Vec.push out (encode.verify.lits.Word.Imm v)
                ok (out3, bad1)
            let p3 ← p1 + 8#usize
            ok (out2, p3, bad3)) = ok (out1, p2, bad2)) :
    out1.val.length ≤ out.val.length + 1 := by
  split at h
  · cases Result.ok_injective h; omega
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  split at h
  · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨o2, b3⟩, h2, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    cases Result.ok_injective h
    cases o with
    | none => cases Result.ok_injective h2; omega
    | some v =>
      simp only at h2
      replace h2 := (bind_eq_ok _ _ _).mp h2; obtain ⟨_, -, h2⟩ := h2
      replace h2 := (bind_eq_ok _ _ _).mp h2; obtain ⟨_, -, h2⟩ := h2
      replace h2 := (bind_eq_ok _ _ _).mp h2; obtain ⟨_, -, h2⟩ := h2
      replace h2 := (bind_eq_ok _ _ _).mp h2; obtain ⟨o3, ho3, h2⟩ := h2
      cases Result.ok_injective h2
      rw [push_ok _ _ _ ho3]; simp
  · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨o2, b3⟩, h2, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    cases Result.ok_injective h
    cases o with
    | none => cases Result.ok_injective h2; omega
    | some v =>
      simp only at h2
      replace h2 := (bind_eq_ok _ _ _).mp h2; obtain ⟨o3, ho3, h2⟩ := h2
      cases Result.ok_injective h2
      rw [push_ok _ _ _ ho3]; simp

/-- `unpack` decodes at most `words` words. -/
theorem unpack_len {b : Slice Std.U8} {at0 len words : Std.Usize}
    {out : alloc.vec.Vec encode.verify.lits.Word}
    (h : encode.verify.lits.unpack b at0 len words = ok (.Ok out)) : out.val.length ≤ words.val := by
  unfold encode.verify.lits.unpack at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨out1, p, bitmap, bad⟩, hl, h⟩ := h
  change (if bad = true then _ else _) = _ at h
  have hlen : out1.val.length ≤ words.val := by
    unfold encode.verify.lits.unpack_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success
      (I := fun x : alloc.vec.Vec encode.verify.lits.Word × Std.Usize × Std.U64 × Std.Usize × Bool =>
        x.1.val.length ≤ x.2.2.2.1.val ∧ x.2.2.2.1.val ≤ words.val)
      (Q := fun y : alloc.vec.Vec encode.verify.lits.Word × Std.Usize × Std.U64 × Bool =>
        y.1.val.length ≤ words.val) _ ?_ ?_ _ _ ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ hl
    · rintro ⟨o0, p0, bm, w, bd⟩ ⟨o2, p2, bm2, w2, bd2⟩ ⟨h1, h2⟩ hb
      try dsimp only at *
      unfold encode.verify.lits.unpack_loop.body at hb
      try dsimp only at hb
      split at hb; swap; · cases Result.ok_injective hb
      rename_i hlt
      split at hb; · cases Result.ok_injective hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨p1, bm1, bad1⟩, -, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨out1', p2', bad2'⟩, hs, hb⟩ := hb
      replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨w1, hw1, hb⟩ := hb
      cases Result.ok_injective hb
      have := unpack_step2 hs
      have hw := add1_ok _ _ hw1
      have : w.val < words.val := hlt
      exact ⟨by omega, by omega⟩
    · rintro ⟨o0, p0, bm, w, bd⟩ y ⟨h1, h2⟩ hb
      try dsimp only at *
      unfold encode.verify.lits.unpack_loop.body at hb
      try dsimp only at hb
      split at hb
      · split at hb
        · cases Result.ok_injective hb; show o0.val.length ≤ words.val; omega
        · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
          replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
          replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
          replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
          cases Result.ok_injective hb
      · cases Result.ok_injective hb; show o0.val.length ≤ words.val; omega
  try dsimp only at h
  split at h; · exact (err_ne h).elim
  split at h; · exact (err_ne h).elim
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  split at h
  · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    split at h
    · exact (err_ne h).elim
    · cases Result.ok_injective h; exact hlen
  · cases Result.ok_injective h; exact hlen


theorem cast_u32_usize' {n : Std.U32} {li : Std.Usize}
    (h : lift (UScalar.cast .Usize n) = ok li) : li.val < 2 ^ 32 := by
  rw [cast_u32_usize h]; have := n.hBounds; simpa [UScalarTy.numBits] using this

theorem branch_ok {T E} {r : core.result.Result T E} {cf}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ (∃ e, r = .Err e ∧ cf = .Break (.Err e)) := by
  cases r with
  | Ok v => left; exact ⟨v, rfl, (Result.ok_injective h).symm⟩
  | Err e => right; exact ⟨e, rfl, (Result.ok_injective h).symm⟩

theorem residual_ne {T} {e : CompileError} {x : T}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame CompileError) (.Err e) = ok (.Ok x)) : False := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

/-- **`decode_areas`**: the read-only area is the first symbol named `beamc_pure_literals`, a
`.rodata` symbol, and both areas have fewer than `2 ^ 29` words. -/
theorem decode_areas_spec {out : encode.CompiledProgram} {d : encode.verify.lits.Decoded}
    (h : encode.verify.lits.decode_areas out = ok (.Ok d)) :
    (∃ i s, encode.verify.lits.find out (toStr "beamc_pure_literals") = ok (some i) ∧
      out.symbols.val[i.val]? = some s ∧ s.section = .Rodata) ∧
    d.areas.ro.val.length < 2 ^ 29 ∧ d.areas.storage.val.length < 2 ^ 29 ∧
    (d.areas.storage.val ≠ [] → out.literal_bss_size.val ≠ 0) := by
  unfold encode.verify.lits.decode_areas at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => exact (err_ne h).elim
  | some i =>
  try dsimp only at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o1, -, h⟩ := h
  cases o1 with
  | none => exact (err_ne h).elim
  | some i1 =>
  try dsimp only at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ps, hps, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨hs, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b, hb, h⟩ := h
  split at h; · exact (err_ne h).elim
  rename_i hbf
  have sec : ps.section = .Rodata := (sec_ne hb).mp (by simpa using hbf)
  obtain ⟨hil, hpse⟩ := vidx_ok _ _ _ hps
  have pure_ok : ∃ i s, encode.verify.lits.find out (toStr "beamc_pure_literals") = ok (some i) ∧
      out.symbols.val[i.val]? = some s ∧ s.section = .Rodata := by
    unfold encode.verify.lits.find_pure abi_names.tables.PURE_LITERALS_SYMBOL at ho
    exact ⟨i, ps, ho, by rw [hpse]; exact List.getElem?_eq_getElem hil, sec⟩
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, -, h⟩ := h
  split at h; · exact (err_ne h).elim
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ro_base, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ro_len, hrl, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨hb', -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨r, hr, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cf, hcf, h⟩ := h
  rcases branch_ok hcf with ⟨val, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · exact (residual_ne h).elim
  try dsimp only at h
  have hro : val.val.length < 2 ^ 29 := by
    have := ro_words_len hr; have := cast_u32_usize' hrl; omega
  split at h
  · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    split at h; · exact (err_ne h).elim
    split at h; · exact (err_ne h).elim
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
    cases Result.ok_injective h
    exact ⟨pure_ok, hro, by simp [alloc.vec.Vec.new], by simp [alloc.vec.Vec.new]⟩
  split at h
  swap; · exact (err_ne h).elim
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o2, -, h⟩ := h
  cases o2 with
  | none => exact (err_ne h).elim
  | some v =>
  try dsimp only at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨storage_len, hsl, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o3, -, h⟩ := h
  cases o3 with
  | none => exact (err_ne h).elim
  | some v1 =>
  try dsimp only at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  split at h; · exact (err_ne h).elim
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  split at h; · exact (err_ne h).elim
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  split at h; · exact (err_ne h).elim
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i8, hi8, h⟩ := h
  split at h; · exact (err_ne h).elim
  rename_i hi8f
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i10, hi10, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨r1, hr1, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cf1, hcf1, h⟩ := h
  rcases branch_ok hcf1 with ⟨val1, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  swap; · exact (residual_ne h).elim
  try dsimp only at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
  cases Result.ok_injective h
  have := unpack_len hr1
  have e10 : i10.val = storage_len.val / 8 := by
    obtain ⟨z, hz, ez⟩ := UScalar.div_spec storage_len (y := 8#usize) (by decide)
    rw [hi10] at hz; cases Result.ok_injective hz; rw [ez]; rfl
  have := cast_u32_usize' hsl
  have e8 : i8.val = storage_len.val := by simpa using hi8f
  have e8' := cast_u32_usize hi8
  refine ⟨pure_ok, hro, (by show val1.val.length < 2 ^ 29; omega), fun hne => ?_⟩
  have : 0 < val1.val.length := List.length_pos_iff.mpr hne
  omega


/-! ## `area_symbols`: the storage symbol -/

theorem toStr_len_ne :
    (toStr "beamc_pure_literals").val ≠ (toStr "beamc_literal_storage").val ∧
    (toStr "beamc_literals").val ≠ (toStr "beamc_literal_storage").val := by
  constructor <;> decide +kernel

/-- `area_symbol_kind`: a symbol named `beamc_literal_storage` is kind 3 (at `.bss` offset 0)
or kind 4 (misplaced), and only such a symbol is kind 3. -/
theorem kind_spec {s : encode.DefinedSymbol} {bss : Std.U32} {k : Std.U8}
    (h : encode.verify.objlits.area_symbol_kind s bss = ok k) :
    (beamc_core.utf8Bytes s.name = abi_names.tables.LITERAL_STORAGE_SYMBOL.val →
      k = 4#u8 ∨ (k = 3#u8 ∧ s.section = .Bss ∧ s.offset = 0#u32)) ∧
    (k = 3#u8 → beamc_core.utf8Bytes s.name = abi_names.tables.LITERAL_STORAGE_SYMBOL.val) := by
  unfold encode.verify.objlits.area_symbol_kind at h
  have pne := toStr_len_ne
  unfold abi_names.tables.LITERAL_STORAGE_SYMBOL
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b, hb, h⟩ := h
  have eb := str_eq hb
  unfold abi_names.tables.PURE_LITERALS_SYMBOL at eb
  split at h
  · rename_i hbt
    have np := eb.mp hbt
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, -, h⟩ := h
    refine ⟨fun e => absurd (np.symm.trans e) pne.1, fun h3 => ?_⟩
    split at h
    · split at h <;> (cases Result.ok_injective h; simp at h3)
    · cases Result.ok_injective h; simp at h3
  · rename_i hbf
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, hb1, h⟩ := h
    have eb1 := str_eq hb1
    unfold beamc_core.abi.SYM_LITERALS at eb1
    split at h
    · rename_i hb1t
      have nl := eb1.mp hb1t
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b2, -, h⟩ := h
      refine ⟨fun e => absurd (nl.symm.trans e) pne.2, fun h3 => ?_⟩
      split at h <;> (cases Result.ok_injective h; simp at h3)
    · rename_i hb1f
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b2, hb2, h⟩ := h
      have eb2 := str_eq hb2
      unfold abi_names.tables.LITERAL_STORAGE_SYMBOL at eb2
      split at h
      · rename_i hb2t
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b3, hb3, h⟩ := h
        have es : b3 = true ↔ s.section = .Bss := by
          unfold encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq at hb3
          cases Result.ok_injective hb3
          cases hsec : s.section <;> simp [encode.SymSection.read_discriminant]
        refine ⟨fun _ => ?_, fun _ => eb2.mp hb2t⟩
        split at h
        · rename_i hb3t
          split at h
          · rename_i ho
            split at h
            · split at h <;> (cases Result.ok_injective h; simp_all)
            · cases Result.ok_injective h; simp
          · cases Result.ok_injective h; simp
        · cases Result.ok_injective h; simp
      · rename_i hb2f
        refine ⟨fun e => absurd (eb2.mpr e) hb2f, fun h3 => ?_⟩
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
        replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, -, h⟩ := h
        try dsimp only at h
        split at h
        · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
          split at h
          · cases Result.ok_injective h; simp at h3
          · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨_, -, h⟩ := h
            split at h <;> (cases Result.ok_injective h; simp at h3)
        · cases Result.ok_injective h; simp at h3

/-- **`area_symbols`**: in an object the check accepts, every symbol named
`beamc_literal_storage` is at `.bss` offset 0, and there is one when the literal `.bss` is not
empty. -/
theorem area_symbols_storage {view : encode.CompiledProgram}
    (h : encode.verify.objlits.area_symbols view = ok (.Ok ())) :
    (∀ s ∈ view.symbols.val, beamc_core.utf8Bytes s.name = abi_names.tables.LITERAL_STORAGE_SYMBOL.val →
      s.section = .Bss ∧ s.offset = 0#u32) ∧
    (view.literal_bss_size ≠ 0#u32 → ∃ s ∈ view.symbols.val,
      beamc_core.utf8Bytes s.name = abi_names.tables.LITERAL_STORAGE_SYMBOL.val) := by
  unfold encode.verify.objlits.area_symbols at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨⟨bss, pu, hd, st, ok1⟩, hl, h⟩ := h
  change (do let want ← (if bss = 0#u32 then ok 0#usize else ok 1#usize); _) = _ at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨want, hwant, h⟩ := h
  split at h; swap; · exact (err_ne h).elim
  rename_i hok1
  split at h; swap; · exact (err_ne h).elim
  split at h; swap; · exact (err_ne h).elim
  split at h; swap; · exact (err_ne h).elim
  rename_i hst
  unfold encode.verify.objlits.area_symbols_loop at hl
  have := BeamcProofs.Opt.Escape.loop_success
    (I := fun x : Std.Usize × Std.Usize × Std.Usize × Bool × Std.Usize =>
      (x.2.2.2.1 = true → ∀ j < x.2.2.2.2.val, ∀ s, view.symbols.val[j]? = some s →
        beamc_core.utf8Bytes s.name = abi_names.tables.LITERAL_STORAGE_SYMBOL.val →
          s.section = .Bss ∧ s.offset = 0#u32) ∧
      (x.2.2.1.val ≠ 0 → ∃ s ∈ view.symbols.val,
        beamc_core.utf8Bytes s.name = abi_names.tables.LITERAL_STORAGE_SYMBOL.val))
    (Q := fun y : Std.U32 × Std.Usize × Std.Usize × Std.Usize × Bool =>
      y.1 = view.literal_bss_size ∧
      (y.2.2.2.2 = true → ∀ s ∈ view.symbols.val,
        beamc_core.utf8Bytes s.name = abi_names.tables.LITERAL_STORAGE_SYMBOL.val →
          s.section = .Bss ∧ s.offset = 0#u32) ∧
      (y.2.2.2.1.val ≠ 0 → ∃ s ∈ view.symbols.val,
        beamc_core.utf8Bytes s.name = abi_names.tables.LITERAL_STORAGE_SYMBOL.val)) _ ?_ ?_ _ _
    ⟨fun _ j hj => by simp at hj, fun h0 => by simp at h0⟩ hl
  · obtain ⟨ebss, hall, hex⟩ := this
    subst ebss
    refine ⟨hall hok1, fun hne => hex ?_⟩
    have : want = 1#usize := by
      split at hwant
      · exact absurd (by assumption) hne
      · exact (Result.ok_injective hwant).symm
    subst this
    rw [hst]; simp
  · rintro ⟨p0, h0, s0, o0, i0⟩ ⟨p2, h2, s2, o2, i2⟩ ⟨hI1, hI2⟩ hb
    try dsimp only at *
    unfold encode.verify.objlits.area_symbols_loop.body at hb
    try dsimp only at hb
    split at hb; swap; · cases Result.ok_injective hb
    split at hb; swap; · cases Result.ok_injective hb
    rename_i hlt ho
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨ds, hds, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨k, hk, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨⟨p1, h1, s1, o1⟩, hk2, hb⟩ := hb
    replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨i1, hi1, hb⟩ := hb
    have e := Result.ok_injective hb
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    subst e1 e2 e3 e4 e5
    obtain ⟨hil, hdse⟩ := vidx_ok _ _ _ hds
    have hsym : view.symbols.val[i0.val]? = some ds := by
      rw [hdse]; exact List.getElem?_eq_getElem hil
    obtain ⟨kS, k3⟩ := kind_spec hk
    have ei1 := add1_ok _ _ hi1
    -- what the step did with `k`
    have step : (o1 = true → k ≠ 4#u8) ∧ (o1 = true → o0 = true) ∧
        (s1.val ≠ 0 → s0.val ≠ 0 ∨ k = 3#u8) := by
      split at hk2
      · rename_i hk1
        replace hk2 := (bind_eq_ok _ _ _).mp hk2; obtain ⟨_, -, hk2⟩ := hk2
        cases Result.ok_injective hk2
        exact ⟨fun _ e => (by rw [e] at hk1; cases hk1), fun h => h, fun h => Or.inl h⟩
      · rename_i hk1
        replace hk2 := (bind_eq_ok _ _ _).mp hk2; obtain ⟨⟨i2', i3', b'⟩, h3, hk2⟩ := hk2
        cases Result.ok_injective hk2
        split at h3
        · rename_i hk2'
          replace h3 := (bind_eq_ok _ _ _).mp h3; obtain ⟨_, -, h3⟩ := h3
          cases Result.ok_injective h3
          exact ⟨fun _ e => (by rw [e] at hk2'; cases hk2'), fun h => h, fun h => Or.inl h⟩
        · rename_i hk2'
          replace h3 := (bind_eq_ok _ _ _).mp h3; obtain ⟨⟨i4', b1'⟩, h4, h3⟩ := h3
          cases Result.ok_injective h3
          split at h4
          · rename_i hk3
            replace h4 := (bind_eq_ok _ _ _).mp h4; obtain ⟨st2, hst2, h4⟩ := h4
            cases Result.ok_injective h4
            exact ⟨fun _ e => (by rw [e] at hk3; cases hk3), fun h => h, fun _ => Or.inr hk3⟩
          · rename_i hk3
            replace h4 := (bind_eq_ok _ _ _).mp h4; obtain ⟨b2', hb2', h4⟩ := h4
            cases Result.ok_injective h4
            split at hb2'
            · cases Result.ok_injective hb2'; exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => Or.inl h⟩
            · cases Result.ok_injective hb2'
              rename_i hk4
              exact ⟨fun _ => hk4, fun h => h, fun h => Or.inl h⟩
    refine ⟨fun ho1 j hj s hs hn => ?_, fun hs1 => ?_⟩
    · rw [ei1] at hj
      by_cases e : j = i0.val
      · subst e
        rw [hsym] at hs; cases hs
        rcases kS hn with h4 | ⟨-, hb', ho'⟩
        · exact absurd h4 (step.1 ho1)
        · exact ⟨hb', ho'⟩
      · exact hI1 (step.2.1 ho1) j (by omega) s hs hn
    · rcases step.2.2 hs1 with h | h
      · exact hI2 h
      · exact ⟨ds, List.mem_of_getElem? hsym, k3 h⟩
  · rintro ⟨p0, h0, s0, o0, i0⟩ y ⟨hI1, hI2⟩ hb
    try dsimp only at *
    unfold encode.verify.objlits.area_symbols_loop.body at hb
    try dsimp only at hb
    split at hb
    · split at hb
      · replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        replace hb := (bind_eq_ok _ _ _).mp hb; obtain ⟨_, -, hb⟩ := hb
        cases Result.ok_injective hb
      · cases Result.ok_injective hb
        exact ⟨rfl, fun h => by simp_all, hI2⟩
    · rename_i hlt
      cases Result.ok_injective hb
      refine ⟨rfl, fun ho s hs hn => ?_, hI2⟩
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
      have := (List.getElem?_eq_some_iff.mp hj).1
      have : view.symbols.val.length ≤ i0.val := by simpa [alloc.vec.Vec.len] using hlt
      exact hI1 ho j (by omega) s hj hn


/-! ## Glue for the composition -/

theorem pure_bytes : beamc_core.utf8Bytes "beamc_pure_literals" = (toStr "beamc_pure_literals").val := by
  first | rfl | decide +kernel

theorem storage_bytes :
    beamc_core.utf8Bytes "beamc_literal_storage" = (toStr "beamc_literal_storage").val := by
  first | rfl | decide +kernel

/-- An accepted object check accepted the object's area symbols. -/
theorem objlits_area_symbols {snap : encode.verify.objlits.LitSnapshot} {view : encode.CompiledProgram}
    {outside : Slice String} (h : encode.verify.objlits.check snap view outside = ok (.Ok ())) :
    encode.verify.objlits.area_symbols view = ok (.Ok ()) := by
  unfold encode.verify.objlits.check at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨r, hr, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cf, hcf, h⟩ := h
  rcases branch_ok hcf with ⟨v, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · cases v; exact hr
  · exact (residual_ne h).elim

/-- `decode` is `decode_areas` with the header relocations checked. -/
theorem decode_areas_of_decode {out : encode.CompiledProgram} {a : encode.verify.lits.Areas}
    (h : encode.verify.lits.decode out = ok (.Ok a)) :
    ∃ d, encode.verify.lits.decode_areas out = ok (.Ok d) ∧ d.areas = a := by
  unfold encode.verify.lits.decode at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨r, hr, h⟩ := h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨cf, hcf, h⟩ := h
  rcases branch_ok hcf with ⟨d, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · try dsimp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b, -, h⟩ := h
    split at h
    · cases Result.ok_injective h; exact ⟨d, hr, rfl⟩
    · exact (err_ne h).elim
  · exact (residual_ne h).elim

/-- `pure_offset`: the offset of the first symbol named `beamc_pure_literals`. -/
theorem pure_offset_spec {p : encode.CompiledProgram} {x : Std.U32}
    (h : encode.verify.objlits.pure_offset p = ok (.Ok x)) :
    ∃ i s, encode.verify.lits.find p (toStr "beamc_pure_literals") = ok (some i) ∧
      p.symbols.val[i.val]? = some s ∧ s.offset = x := by
  unfold encode.verify.objlits.pure_offset encode.verify.lits.find_pure abi_names.tables.PURE_LITERALS_SYMBOL at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨o, ho, h⟩ := h
  cases o with
  | none => exact (err_ne h).elim
  | some i =>
    try dsimp only at h
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨ds, hds, h⟩ := h
    cases Result.ok_injective h
    obtain ⟨hil, hdse⟩ := vidx_ok _ _ _ hds
    exact ⟨i, ds, ho, by rw [hdse]; exact List.getElem?_eq_getElem hil, rfl⟩

/-- `place_of`: a `.rodata` symbol at or after the pure area, relative to it, or a `.bss`
symbol as is. -/
theorem place_of_spec {s : encode.DefinedSymbol} {pure : Std.U32} {a : encode.verify.objlits.LitAt}
    (h : encode.verify.objlits.place_of s pure = ok (some a)) :
    (s.section = .Rodata ∧ a.section = .Rodata ∧ pure.val ≤ s.offset.val ∧
      a.offset.val = s.offset.val - pure.val) ∨
    (s.section = .Bss ∧ a.section = .Bss ∧ a.offset = s.offset) := by
  unfold encode.verify.objlits.place_of at h
  replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b, hb, h⟩ := h
  have eb : b = true ↔ s.section = .Rodata := by
    unfold encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq at hb
    cases Result.ok_injective hb
    cases s.section <;> simp [encode.SymSection.read_discriminant]
  split at h
  · rename_i hbt
    split at h
    · rename_i hge
      replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨i, hi, h⟩ := h
      cases Result.ok_injective h
      left
      refine ⟨eb.mp hbt, rfl, hge, ?_⟩
      have e := UScalar.sub_equiv s.offset pure
      rw [hi] at e; simp at e; simp; omega
    · replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, hb1, h⟩ := h
      have := eb.mp hbt
      unfold encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq at hb1
      cases Result.ok_injective hb1
      rw [this] at h
      simp [encode.SymSection.read_discriminant] at h
  · rename_i hbf
    replace h := (bind_eq_ok _ _ _).mp h; obtain ⟨b1, hb1, h⟩ := h
    have eb1 : b1 = true ↔ s.section = .Bss := by
      unfold encode.SymSection.Insts.CoreCmpPartialEqSymSection.eq at hb1
      cases Result.ok_injective hb1
      cases s.section <;> simp [encode.SymSection.read_discriminant]
    split at h
    · cases Result.ok_injective h
      right; exact ⟨eb1.mp (by assumption), rfl, rfl⟩
    · cases Result.ok_injective h

end BeamcProofs.EncodeVerify.LitAreas
