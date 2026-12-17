/-
The certified build's validator (`encode::verify::verify_encoded_layout_certified`, V1b, with V5's
`NarrowKinds`): when it accepts, every step of the witness is one of the certified rules
(`STEP_OP`, `STEP_PRIM`, `STEP_RT`, `STEP_GROW_CALL`; no jump table), over exactly one Mach op,
with no outlined stub and no AArch64 frame-move outlining, and `verify_encoded_layout` accepted the
same witness; a step whose first op is a `Label` is a `STEP_OP` step and one whose first op is a
`PrimDesc` a `STEP_PRIM` step and one whose first op is a `CallRt` a `STEP_RT` step
(`verify_certified_opKinds`). The theorems about the certified build
need only those rules.
-/
import BeamcCore.Verify.Funs

open Aeneas Aeneas.Std Result ControlFlow
set_option maxHeartbeats 1000000

namespace BeamcProofs.EncodeVerify.Certified

open BeamcCore.Verify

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

private theorem add1_ok (k k1 : Std.Usize) (h : k + 1#usize = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  rw [h] at this; simp at this; simpa using this.2.1

private theorem vidx {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) :
    ∃ hi : i.val < v.val.length, x = v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  have e : v[i.val]? = v.val[i.val]? := rfl
  rcases hx : v.val[i.val]? with _ | y
  · rw [e, hx] at h; simp at h
  · rw [e, hx] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi, (Result.ok_injective h).symm⟩

/-- A step of the certified rules (`verify_encoded_layout_certified`'s pre-check): kind
`STEP_OP`, `STEP_PRIM`, `STEP_RT` or `STEP_GROW_CALL` (V5's `NarrowKinds` = {0, 2, 4, 9}), one
Mach op, not outlined, no AArch64 frame-move outlining. -/
def CertifiedStep (s : encode.verify.Step) : Prop :=
  (s.kind = encode.verify.STEP_OP ∨ s.kind = encode.verify.STEP_PRIM ∨
    s.kind = encode.verify.STEP_RT ∨ s.kind = encode.verify.STEP_GROW_CALL) ∧
  s.count = 1#u32 ∧ s.out = encode.verify.OUT_NONE ∧ (s.aux &&& 1#u8) = 0#u8

/-- A step's kind matches its first op in function `g` of `prog` (`op_kind_ok`): a `Label` is a
`STEP_OP` step, a `PrimDesc` a `STEP_PRIM` step, a `CallRt` a `STEP_RT` step, a `Jmp` or `Jcc` a
`STEP_OP` step, a `GrowStack` a `STEP_GROW_CALL` step. -/
def OpKind (prog : BeamcCore.Mach.mach.PhysMachProgram) (g : Nat) (s : encode.verify.Step) : Prop :=
  ∀ f, prog.functions.val[g]? = some f →
    (∀ l, f.ops.val[s.first.val]? = some (.Label l) → s.kind = encode.verify.STEP_OP) ∧
    (∀ d l, f.ops.val[s.first.val]? = some (.PrimDesc d l) → s.kind = encode.verify.STEP_PRIM) ∧
    (∀ y sp, f.ops.val[s.first.val]? = some (.CallRt y sp) → s.kind = encode.verify.STEP_RT) ∧
    (∀ l, f.ops.val[s.first.val]? = some (.Jmp l) → s.kind = encode.verify.STEP_OP) ∧
    (∀ c l, f.ops.val[s.first.val]? = some (.Jcc c l) → s.kind = encode.verify.STEP_OP) ∧
    (∀ fr, f.ops.val[s.first.val]? = some (.GrowStack fr) → s.kind = encode.verify.STEP_GROW_CALL)

private theorem cast_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  scalar_tac

theorem op_kind_true (prog : BeamcCore.Mach.mach.PhysMachProgram) (fi : Std.Usize)
    (s : encode.verify.Step) (h : encode.verify.op_kind_ok prog fi s = ok true) :
    OpKind prog fi.val s := by
  intro f hf
  have hfl : fi.val < prog.functions.val.length := by
    rcases Nat.lt_or_ge fi.val prog.functions.val.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at hf
  have hfv : prog.functions.val[fi.val] = f := by
    rw [List.getElem?_eq_getElem hfl] at hf; exact Option.some.inj hf
  unfold encode.verify.op_kind_ok at h
  have hlt : fi < alloc.vec.Vec.len prog.functions := by
    have : fi.val < (alloc.vec.Vec.len prog.functions).val := by simpa [alloc.vec.Vec.len] using hfl
    exact this
  simp only [hlt, ↓reduceIte] at h
  obtain ⟨i1, hi1, h⟩ := (bind_eq_ok _ _ _).mp h
  have hi1v : i1.val = s.first.val := by
    rw [← (Result.ok_injective hi1 : UScalar.cast .Usize s.first = i1)]; exact cast_val _
  obtain ⟨pmf, hpmf, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_hpml, hpmfv⟩ := vidx hpmf
  rw [hfv] at hpmfv
  subst pmf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l hl
    have hlen : s.first.val < f.ops.val.length := (List.getElem?_eq_some_iff.mp hl).1
    have hlt2 : i1 < alloc.vec.Vec.len f.ops := by
      have : i1.val < (alloc.vec.Vec.len f.ops).val := by simp [alloc.vec.Vec.len]; omega
      exact this
    simp only [hlt2, ↓reduceIte] at h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi3v : i3.val = s.first.val := by
      rw [← (Result.ok_injective hi3 : UScalar.cast .Usize s.first = i3)]; exact cast_val _
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hml, hmov⟩ := vidx hmo
    have hmo' : f.ops.val[i3.val]? = some mo := by rw [hmov]; exact List.getElem?_eq_getElem hml
    rw [hi3v, hl] at hmo'
    have := (Option.some.inj hmo').symm
    subst this
    simpa using Result.ok_injective h
  · intro d l hl
    have hlen : s.first.val < f.ops.val.length := (List.getElem?_eq_some_iff.mp hl).1
    have hlt2 : i1 < alloc.vec.Vec.len f.ops := by
      have : i1.val < (alloc.vec.Vec.len f.ops).val := by simp [alloc.vec.Vec.len]; omega
      exact this
    simp only [hlt2, ↓reduceIte] at h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi3v : i3.val = s.first.val := by
      rw [← (Result.ok_injective hi3 : UScalar.cast .Usize s.first = i3)]; exact cast_val _
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hml, hmov⟩ := vidx hmo
    have hmo' : f.ops.val[i3.val]? = some mo := by rw [hmov]; exact List.getElem?_eq_getElem hml
    rw [hi3v, hl] at hmo'
    have := (Option.some.inj hmo').symm
    subst this
    simpa using Result.ok_injective h
  · intro y sp hl
    have hlen : s.first.val < f.ops.val.length := (List.getElem?_eq_some_iff.mp hl).1
    have hlt2 : i1 < alloc.vec.Vec.len f.ops := by
      have : i1.val < (alloc.vec.Vec.len f.ops).val := by simp [alloc.vec.Vec.len]; omega
      exact this
    simp only [hlt2, ↓reduceIte] at h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi3v : i3.val = s.first.val := by
      rw [← (Result.ok_injective hi3 : UScalar.cast .Usize s.first = i3)]; exact cast_val _
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hml, hmov⟩ := vidx hmo
    have hmo' : f.ops.val[i3.val]? = some mo := by rw [hmov]; exact List.getElem?_eq_getElem hml
    rw [hi3v, hl] at hmo'
    have := (Option.some.inj hmo').symm
    subst this
    simpa using Result.ok_injective h
  · intro l hl
    have hlen : s.first.val < f.ops.val.length := (List.getElem?_eq_some_iff.mp hl).1
    have hlt2 : i1 < alloc.vec.Vec.len f.ops := by
      have : i1.val < (alloc.vec.Vec.len f.ops).val := by simp [alloc.vec.Vec.len]; omega
      exact this
    simp only [hlt2, ↓reduceIte] at h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi3v : i3.val = s.first.val := by
      rw [← (Result.ok_injective hi3 : UScalar.cast .Usize s.first = i3)]; exact cast_val _
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hml, hmov⟩ := vidx hmo
    have hmo' : f.ops.val[i3.val]? = some mo := by rw [hmov]; exact List.getElem?_eq_getElem hml
    rw [hi3v, hl] at hmo'
    have := (Option.some.inj hmo').symm
    subst this
    simpa using Result.ok_injective h
  · intro c l hl
    have hlen : s.first.val < f.ops.val.length := (List.getElem?_eq_some_iff.mp hl).1
    have hlt2 : i1 < alloc.vec.Vec.len f.ops := by
      have : i1.val < (alloc.vec.Vec.len f.ops).val := by simp [alloc.vec.Vec.len]; omega
      exact this
    simp only [hlt2, ↓reduceIte] at h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi3v : i3.val = s.first.val := by
      rw [← (Result.ok_injective hi3 : UScalar.cast .Usize s.first = i3)]; exact cast_val _
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hml, hmov⟩ := vidx hmo
    have hmo' : f.ops.val[i3.val]? = some mo := by rw [hmov]; exact List.getElem?_eq_getElem hml
    rw [hi3v, hl] at hmo'
    have := (Option.some.inj hmo').symm
    subst this
    simpa using Result.ok_injective h
  · intro fr hl
    have hlen : s.first.val < f.ops.val.length := (List.getElem?_eq_some_iff.mp hl).1
    have hlt2 : i1 < alloc.vec.Vec.len f.ops := by
      have : i1.val < (alloc.vec.Vec.len f.ops).val := by simp [alloc.vec.Vec.len]; omega
      exact this
    simp only [hlt2, ↓reduceIte] at h
    obtain ⟨i3, hi3, h⟩ := (bind_eq_ok _ _ _).mp h
    have hi3v : i3.val = s.first.val := by
      rw [← (Result.ok_injective hi3 : UScalar.cast .Usize s.first = i3)]; exact cast_val _
    obtain ⟨mo, hmo, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨hml, hmov⟩ := vidx hmo
    have hmo' : f.ops.val[i3.val]? = some mo := by rw [hmov]; exact List.getElem?_eq_getElem hml
    rw [hi3v, hl] at hmo'
    have := (Option.some.inj hmo').symm
    subst this
    simpa using Result.ok_injective h

private theorem step_ok (s : encode.verify.Step) (b : Bool) (i1 : Std.U8)
    (hb : encode.verify.certified_kind s.kind = ok b) (hi : lift (s.aux &&& 1#u8) = ok i1)
    (h : (((b && (s.count = 1#u32)) && (s.out = encode.verify.OUT_NONE)) && (i1 = 0#u8)) = true) :
    CertifiedStep s := by
  unfold encode.verify.certified_kind at hb
  have hb' := Result.ok_injective hb
  have hi' : (s.aux &&& 1#u8) = i1 := Result.ok_injective hi
  subst hb'
  subst hi'
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hc⟩, ho⟩, ha⟩ := h
  refine ⟨?_, hc, ho, ha⟩
  rcases hk with ((h0 | h2) | h4) | h9
  · exact Or.inl h0
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h4))
  · exact Or.inr (Or.inr (Or.inr h9))

/-- The pre-check over one function's steps: when it ends `true`, it started `true` and every step
of the row is certified. -/
theorem row_true (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (v : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step)) (fi : Std.Usize)
    (ok0 : Bool) (h : encode.verify.verify_encoded_layout_certified_loop0_loop0 prog v ok0 fi 0#usize = ok true) :
    ok0 = true ∧ ∃ row, v.val[fi.val]? = some row ∧
      ∀ s ∈ row.val, CertifiedStep s ∧ OpKind prog fi.val s := by
  unfold encode.verify.verify_encoded_layout_certified_loop0_loop0 at h
  refine loop_ind _
    (fun (z : Bool × Std.Usize) =>
      (v.val[fi.val]?.map (fun r : alloc.vec.Vec encode.verify.Step => r.val.length)).getD 0 - z.2.val)
    (fun z => z.1 = true → ok0 = true ∧ ∀ row, v.val[fi.val]? = some row →
      ∀ j, j < z.2.val → ∀ (hl : j < row.val.length),
        CertifiedStep row.val[j] ∧ OpKind prog fi.val row.val[j])
    (fun b => b = true → ok0 = true ∧ ∃ row, v.val[fi.val]? = some row ∧
      ∀ s ∈ row.val, CertifiedStep s ∧ OpKind prog fi.val s)
    ?_ (ok0, 0#usize) true ?_ h rfl
  · rintro ⟨ok1, k⟩ hinv
    dsimp only at hinv
    simp only [encode.verify.verify_encoded_layout_certified_loop0_loop0.body]
    constructor
    · intro y hy hyt
      obtain ⟨row, hrow, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨hfi, hrowv⟩ := vidx hrow
      have hrowEq : v.val[fi.val]? = some row := by
        rw [List.getElem?_eq_getElem hfi, hrowv]
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        obtain ⟨h0, hall⟩ := hinv hyt
        refine ⟨h0, row, hrowEq, ?_⟩
        intro s hs
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        have hlen : (alloc.vec.Vec.len row).val = row.val.length := by simp [alloc.vec.Vec.len]
        have hk : row.val.length ≤ k.val := by
          have : ¬ k.val < (alloc.vec.Vec.len row).val := hge
          omega
        exact hall row hrowEq j (by omega) hj
    · intro x' hx
      obtain ⟨row, hrow, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hfi, hrowv⟩ := vidx hrow
      have hrowEq : v.val[fi.val]? = some row := by
        rw [List.getElem?_eq_getElem hfi, hrowv]
      split at hx
      · obtain ⟨s, hs, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨b1, hb1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        have hk1v := add1_ok _ _ hk1
        obtain ⟨hkl, hsv⟩ := vidx hs
        refine ⟨?_, ?_⟩
        · intro hand
          simp only [Bool.and_eq_true] at hand
          obtain ⟨hok, hrest⟩ := hand
          obtain ⟨h0, hall⟩ := hinv hok
          refine ⟨h0, ?_⟩
          intro r hr j hj hl
          rw [hrowEq] at hr
          cases Option.some.inj hr
          rw [hk1v] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact hall row hrowEq j hj hl
          · subst hj
            rw [← hsv]
            try simp only [Bool.and_eq_true] at hrest
            obtain ⟨hrest, hb1t⟩ := hrest
            subst hb1t
            exact ⟨step_ok s b i1 hb hi1 (by simpa only [Bool.and_eq_true] using hrest),
              op_kind_true prog fi s hb1⟩
        · have e : (v.val[fi.val]?.map (fun r : alloc.vec.Vec encode.verify.Step => r.val.length)).getD 0
              = row.val.length := by rw [hrowEq]; rfl
          dsimp only
          rw [e]
          have : k.val < row.val.length := hkl
          omega
      · simp at hx
  · intro h1
    exact ⟨h1, fun _ _ j hj => by simp at hj⟩

/-- The pre-check over every function: it returns the witness's own steps and primitive table,
and when it ends `true` every step of every function is certified. -/
theorem all_true (prog : BeamcCore.Mach.mach.PhysMachProgram) (w : encode.EncodeWitness)
    (v : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step)) (pt : encode.prim_table.PrimTable)
    (b : Bool) (h : encode.verify.verify_encoded_layout_certified_loop0 prog w true 0#usize = ok (v, pt, b)) :
    v = w.steps ∧ pt = w.prims ∧
      (b = true → ∀ g row, w.steps.val[g]? = some row →
        ∀ s ∈ row.val, CertifiedStep s ∧ OpKind prog g s) := by
  unfold encode.verify.verify_encoded_layout_certified_loop0 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => w.steps.val.length - z.2.val)
    (fun z => z.1 = true → ∀ g, g < z.2.val → ∀ row, w.steps.val[g]? = some row →
      ∀ s ∈ row.val, CertifiedStep s ∧ OpKind prog g s)
    (fun r => r.1 = w.steps ∧ r.2.1 = w.prims ∧
      (r.2.2 = true → ∀ g row, w.steps.val[g]? = some row →
        ∀ s ∈ row.val, CertifiedStep s ∧ OpKind prog g s))
    ?_ (true, 0#usize) (v, pt, b) ?_ h
  · rintro ⟨ok1, fi⟩ hinv
    dsimp only at hinv
    simp only [encode.verify.verify_encoded_layout_certified_loop0.body]
    have hlen : (alloc.vec.Vec.len w.steps).val = w.steps.val.length := by simp [alloc.vec.Vec.len]
    constructor
    · intro y hy
      split at hy
      · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
      · rename_i hge
        have hy' := Result.ok_injective hy
        simp only [done.injEq] at hy'
        subst hy'
        refine ⟨rfl, rfl, ?_⟩
        intro hok g row hrow s hs
        have hg : g < w.steps.val.length := (List.getElem?_eq_some_iff.mp hrow).1
        have hfi : w.steps.val.length ≤ fi.val := by
          have : ¬ fi.val < (alloc.vec.Vec.len w.steps).val := hge
          omega
        exact hinv hok g (by omega) _ hrow s hs
    · intro x' hx
      split at hx
      · rename_i hlt
        obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
        obtain ⟨fi1, hfi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
        have hx' := Result.ok_injective hx
        simp only [cont.injEq] at hx'
        subst hx'
        have hfi1v := add1_ok _ _ hfi1
        have hltv : fi.val < w.steps.val.length := by
          have : fi.val < (alloc.vec.Vec.len w.steps).val := hlt
          omega
        refine ⟨?_, by dsimp only; omega⟩
        dsimp only
        intro hok g hg row hrow s hs
        subst hok
        obtain ⟨h0, r, hr, hall⟩ := row_true prog w.steps fi ok1 hok2
        rw [hfi1v] at hg
        rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | hg
        · exact hinv h0 g hg row hrow s hs
        · subst hg
          rw [hr] at hrow
          cases Option.some.inj hrow
          exact hall s hs
      · simp at hx
  · intro h1 g hg
    simp at hg

/-- **`verify_certified_narrowKinds`**: when the certified build's validator accepts, every step
of the witness is certified (`CertifiedStep`: V5's `NarrowKinds` {0, 2, 4, 9}, one op, nothing
outlined) and `verify_encoded_layout` accepted the same witness. -/
theorem verify_certified_narrowKinds (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    (∀ row ∈ w.steps.val, ∀ s ∈ row.val, CertifiedStep s) ∧
      encode.verify.verify_encoded_layout prog out w = ok (.Ok x) := by
  unfold encode.verify.verify_encoded_layout_certified at h
  obtain ⟨⟨v, pt, b⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl, hb⟩ := all_true prog w v pt b hl
  cases b
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · obtain ⟨xb, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases xb
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    obtain ⟨ib, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases ib
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    obtain ⟨eb, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases eb
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    obtain ⟨rb, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rb
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    -- every primitive descriptor is of a certified kind (`prims_certified`)
    obtain ⟨pb, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases pb
    · exfalso
      obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      cases Result.ok_injective h
    refine ⟨fun row hrow s hs => ?_, h⟩
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hrow
    exact (hb rfl g _ (List.getElem?_eq_getElem hg) s hs).1

/-- **`verify_certified_opKinds`** (Front B's `NarrowWit.label_op` and `ENC-IN-PRIMKIND`): when the
certified build's validator accepts, a step whose first op is a `Label` is a `STEP_OP` step and
one whose first op is a `PrimDesc` is a `STEP_PRIM` step, one whose first op is a `CallRt` a
`STEP_RT` step (Front B's E4 `layout_rtCall`), and one whose first op is a `Jmp` or `Jcc` a `STEP_OP`
step (LV's `BranchKind`, #1362), and one whose first op is a `GrowStack` a `STEP_GROW_CALL` step
(Front B's E4 GROW_CALL). -/
theorem verify_certified_opKinds (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    (∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) l, prog.functions.val[i]? = some f → w.steps.val[i]? = some v →
      v.val[j]? = some st → f.ops.val[st.first.val]? = some (.Label l) →
      st.kind = encode.verify.STEP_OP) ∧
    (∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) d l, prog.functions.val[i]? = some f → w.steps.val[i]? = some v →
      v.val[j]? = some st → f.ops.val[st.first.val]? = some (.PrimDesc d l) →
      st.kind = encode.verify.STEP_PRIM) ∧
    (∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) y sp, prog.functions.val[i]? = some f → w.steps.val[i]? = some v →
      v.val[j]? = some st → f.ops.val[st.first.val]? = some (.CallRt y sp) →
      st.kind = encode.verify.STEP_RT) ∧
    (∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) l, prog.functions.val[i]? = some f → w.steps.val[i]? = some v →
      v.val[j]? = some st → f.ops.val[st.first.val]? = some (.Jmp l) →
      st.kind = encode.verify.STEP_OP) ∧
    (∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) c l, prog.functions.val[i]? = some f → w.steps.val[i]? = some v →
      v.val[j]? = some st → f.ops.val[st.first.val]? = some (.Jcc c l) →
      st.kind = encode.verify.STEP_OP) ∧
    (∀ (i : Nat) (f : BeamcCore.Mach.mach.PhysMachFunction) (v : alloc.vec.Vec encode.verify.Step) (j : Nat)
      (st : encode.verify.Step) fr, prog.functions.val[i]? = some f → w.steps.val[i]? = some v →
      v.val[j]? = some st → f.ops.val[st.first.val]? = some (.GrowStack fr) →
      st.kind = encode.verify.STEP_GROW_CALL) := by
  unfold encode.verify.verify_encoded_layout_certified at h
  obtain ⟨⟨v0, pt, b⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl, hb⟩ := all_true prog w v0 pt b hl
  cases b
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  have hst : ∀ i v j st, w.steps.val[i]? = some v → v.val[j]? = some st → OpKind prog i st :=
    fun i v j st hv hs => (hb rfl i v hv st (List.mem_of_getElem? hs)).2
  exact ⟨fun i f v j st l hf hv hs hop => (hst i v j st hv hs f hf).1 l hop,
    fun i f v j st d l hf hv hs hop => (hst i v j st hv hs f hf).2.1 d l hop,
    fun i f v j st y sp hf hv hs hop => (hst i v j st hv hs f hf).2.2.1 y sp hop,
    fun i f v j st l hf hv hs hop => (hst i v j st hv hs f hf).2.2.2.1 l hop,
    fun i f v j st c l hf hv hs hop => (hst i v j st hv hs f hf).2.2.2.2.1 c l hop,
    fun i f v j st fr hf hv hs hop => (hst i v j st hv hs f hf).2.2.2.2.2 fr hop⟩

/-! ## Every function has an x-entry, at distinct offsets -/

private theorem vidx_mut {α} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    {back : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, back)) :
    i.val < v.val.length ∧ back = alloc.vec.Vec.set v i := by
  rw [alloc.vec.Vec.index_mut_slice_index] at h
  unfold alloc.vec.Vec.index_mut_usize at h
  obtain ⟨y, hy, h⟩ := (bind_eq_ok _ _ _).mp h
  have h := Result.ok_injective h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hi, -⟩ := vidx (by rw [alloc.vec.Vec.index_slice_index]; exact hy)
  exact ⟨hi, rfl⟩

/-- The x-entry offset of function `j` of `v`. -/
private def xeOf (v : alloc.vec.Vec encode.CompiledFunc) (j : Nat) : Nat :=
  ((v.val[j]?).map (·.xentry.val)).getD 0

private theorem xentries_loop (v : alloc.vec.Vec encode.CompiledFunc) :
    ∀ x y, (fun (z : alloc.vec.Vec Bool × Bool × Std.Usize) => z.2.1 = true →
        (∀ j, j < z.2.2.val → j < v.val.length → xeOf v j ≠ 0 ∧ z.1.val[xeOf v j]? = some true) ∧
        ∀ j1 j2, j1 < z.2.2.val → j2 < z.2.2.val → j1 < v.val.length → j2 < v.val.length →
          xeOf v j1 = xeOf v j2 → j1 = j2) x →
      loop (fun (z : alloc.vec.Vec Bool × Bool × Std.Usize) =>
        encode.verify.xentries_certified_loop.body v z.1 z.2.1 z.2.2) x = ok y →
      y = true → (∀ j, j < v.val.length → xeOf v j ≠ 0) ∧
        ∀ j1 j2, j1 < v.val.length → j2 < v.val.length → xeOf v j1 = xeOf v j2 → j1 = j2 := by
  refine loop_ind _ (fun z => v.val.length - z.2.2.val) _ _ ?_
  rintro ⟨seen, ok1, g⟩ hinv
  dsimp only at hinv
  simp only [encode.verify.xentries_certified_loop.body]
  have hlen : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      have hg : v.val.length ≤ g.val := by
        have : ¬ g.val < (alloc.vec.Vec.len v).val := hge
        omega
      obtain ⟨h1, h2⟩ := hinv hyt
      exact ⟨fun j hj => (h1 j (by omega) hj).1,
        fun j1 j2 hj1 hj2 => h2 j1 j2 (by omega) (by omega) hj1 hj2⟩
  · intro x' hx
    split at hx
    · rename_i hlt
      have hgl : g.val < v.val.length := by rw [← hlen]; exact hlt
      obtain ⟨cf, hcf, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨_, hcfv⟩ := vidx hcf
      obtain ⟨o, ho, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hov : o.val = xeOf v g.val := by
        simp only [lift, ok.injEq] at ho
        rw [← ho, hcfv]; simp [xeOf, List.getElem?_eq_getElem hgl]
      obtain ⟨⟨seen1, ok2⟩, hso, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨g1, hg1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hg1v := add1_ok _ _ hg1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨?_, by simp only; omega⟩
      simp only
      intro hok2
      split at hso
      · rename_i hne
        have hne' : o.val ≠ 0 := by
          intro h0
          have ho0 : o = 0#usize := UScalar.eq_of_val_eq (by simpa using h0)
          rw [ho0] at hne
          simp at hne
        split at hso
        · rename_i hol
          have hol' : o.val < seen.val.length := by simpa [alloc.vec.Vec.len] using hol
          obtain ⟨b, hb, hso⟩ := (bind_eq_ok _ _ _).mp hso
          obtain ⟨_, hbv⟩ := vidx hb
          obtain ⟨ok3, hok3, hso⟩ := (bind_eq_ok _ _ _).mp hso
          obtain ⟨⟨old, back⟩, hbk, hso⟩ := (bind_eq_ok _ _ _).mp hso
          obtain ⟨-, rfl⟩ := vidx_mut hbk
          have hso' := Result.ok_injective hso
          simp only [Prod.mk.injEq] at hso'
          obtain ⟨rfl, rfl⟩ := hso'
          have hb0 : b = false ∧ ok1 = true := by
            cases b
            · simp only [Bool.false_eq_true, ite_false, ok.injEq, if_false] at hok3
              exact ⟨rfl, hok3.trans hok2⟩
            · simp only [ite_true, ok.injEq, if_true] at hok3
              subst hok3; cases hok2
          obtain ⟨rfl, hok1⟩ := hb0
          obtain ⟨h1, h2⟩ := hinv hok1
          have hseen_o : seen.val[o.val]? = some false := by
            rw [List.getElem?_eq_getElem hol', hbv]
          have hset : ∀ k, (alloc.vec.Vec.set seen o true).val[k]? =
              if k = o.val then some true else seen.val[k]? := by
            intro k
            rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
            by_cases hk : o.val = k
            · subst hk; simp [hol']
            · simp [hk, Ne.symm hk]
          have hold : ∀ j, j < g.val → j < v.val.length → xeOf v j ≠ o.val := by
            intro j hj hjl he
            have := (h1 j hj hjl).2
            rw [he, hseen_o] at this
            cases this
          refine ⟨fun j hj hjl => ?_, fun j1 j2 hj1 hj2 hj1l hj2l he => ?_⟩
          · rw [hg1v] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · refine ⟨(h1 j hj hjl).1, ?_⟩
              rw [hset]
              split
              · rfl
              · exact (h1 j hj hjl).2
            · rw [← hov]
              exact ⟨hne', by rw [hset]; simp⟩
          · rw [hg1v] at hj1 hj2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hj1 | rfl <;>
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj2 | rfl
            · exact h2 j1 j2 hj1 hj2 hj1l hj2l he
            · exact absurd (he.trans hov.symm) (hold j1 hj1 hj1l)
            · exact absurd (he.symm.trans hov.symm) (hold j2 hj2 hj2l)
            · rfl
        · have := Result.ok_injective hso
          simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          cases hok2
      · have := Result.ok_injective hso
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        cases hok2
    · cases Result.ok_injective hx

/-- **`verify_certified_xentries`** (Front B's `InstX86Layout.xentries`, lead ruling 12-13 (B)): when
the certified build's validator accepts, every function of `out` has an x-entry (`xentry ≠ 0`) and
no two functions' x-entries are at the same offset. -/
theorem verify_certified_xentries (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    (∀ (j : Nat) (f : encode.CompiledFunc), out.funcs.val[j]? = some f → f.xentry.val ≠ 0) ∧
    ∀ (j1 j2 : Nat) (f1 f2 : encode.CompiledFunc), out.funcs.val[j1]? = some f1 →
      out.funcs.val[j2]? = some f2 → f1.xentry = f2.xentry → j1 = j2 := by
  unfold encode.verify.verify_encoded_layout_certified at h
  obtain ⟨⟨v0, pt, b⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨xb, hxb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases xb
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  unfold encode.verify.xentries_certified at hxb
  obtain ⟨seen, -, hxb⟩ := (bind_eq_ok _ _ _).mp hxb
  unfold encode.verify.xentries_certified_loop at hxb
  obtain ⟨h1, h2⟩ := xentries_loop out.funcs (seen, true, 0#usize) true
    (fun _ => ⟨fun j hj => by simp at hj, fun j1 j2 hj => by simp at hj⟩) hxb rfl
  refine ⟨fun j f hf => ?_, fun j1 j2 f1 f2 hf1 hf2 he => ?_⟩
  · have hl := (List.getElem?_eq_some_iff.mp hf).1
    have := h1 j hl
    simpa [xeOf, hf] using this
  · have hl1 := (List.getElem?_eq_some_iff.mp hf1).1
    have hl2 := (List.getElem?_eq_some_iff.mp hf2).1
    exact h2 j1 j2 hl1 hl2 (by simp [xeOf, hf1, hf2, he])

/-- **`verify_certified_funcIds`**: when the certified build's validator accepts, its function-id
check (`func_ids_unreserved`, K2's `nfuncs`) accepted the function count. -/
theorem verify_certified_funcIds (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    encode.verify.func_ids_unreserved (alloc.vec.Vec.len prog.functions) = ok true := by
  unfold encode.verify.verify_encoded_layout_certified at h
  obtain ⟨⟨v0, pt, b⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨xb, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases xb
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨ib, hib, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ib
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  exact hib

/-! ## The export table's keys, functions and arities -/

private theorem ids_loop (v : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction) (nf : Std.Usize) :
    ∀ x y, (fun (z : Bool × Std.Usize) => z.1 = true →
        ∀ j (fn : BeamcCore.Mach.mach.PhysMachFunction), j < z.2.val → v.val[j]? = some fn →
          fn.id.val = j) x →
      loop (fun (z : Bool × Std.Usize) =>
        encode.verify.exports_certified_loop0.body v nf z.1 z.2) x = ok y →
      y = true → nf.val = v.val.length →
        ∀ j (fn : BeamcCore.Mach.mach.PhysMachFunction), v.val[j]? = some fn → fn.id.val = j := by
  refine loop_ind _ (fun z => nf.val - z.2.val) _ _ ?_
  rintro ⟨ok1, g⟩ hinv
  dsimp only at hinv
  simp only [encode.verify.exports_certified_loop0.body]
  constructor
  · intro y hy hyt hnf
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      intro j fn hj
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      exact hinv hyt j fn (by have : ¬ g.val < nf.val := hge; omega) hj
  · intro x' hx
    split at hx
    · rename_i hlt
      obtain ⟨pmf, hpmf, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hgl, hpv⟩ := vidx hpmf
      obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      simp only [lift, ok.injEq] at hi1
      subst hi1
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨g1, hg1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hg1v := add1_ok _ _ hg1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      have hlt' : g.val < nf.val := hlt
      refine ⟨?_, by simp only; omega⟩
      dsimp only
      intro hok2t j fn hj hjf
      have hid : (UScalar.cast .Usize pmf.id).val = g.val ∧ ok1 = true := by
        by_cases hb : (UScalar.cast .Usize pmf.id != g) = true
        · rw [if_pos hb] at hok2
          have := Result.ok_injective hok2; subst this; cases hok2t
        · rw [if_neg hb] at hok2
          have := Result.ok_injective hok2; subst this
          have he : pmf.id.val = g.val := by simpa using hb
          exact ⟨by rw [cast_val]; exact he, hok2t⟩
      rw [hg1v] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hinv hid.2 j fn hj hjf
      · rw [List.getElem?_eq_getElem hgl, ← hpv] at hjf
        cases Option.some.inj hjf
        rw [← cast_val]; exact hid.1
    · cases Result.ok_injective hx

private theorem dup_loop (v : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId))
    (n : Std.Usize) (m f ar : Std.U32) (ok0 : Bool) (j0 : Nat) :
    ∀ x y, (fun (z : Bool × Std.Usize) => j0 ≤ z.2.val ∧ (z.1 = true → ok0 = true ∧
        ∀ (j : Nat) (m2 f2 a2 : Std.U32) (fd : BeamcCore.Opt.ssa.FuncId), j0 ≤ j → j < z.2.val → v.val[j]? = some (m2, f2, a2, fd) →
          ¬ (m2 = m ∧ f2 = f ∧ a2 = ar))) x →
      loop (fun (z : Bool × Std.Usize) =>
        encode.verify.exports_certified_loop1_loop0.body v n m f ar z.1 z.2) x = ok y →
      y = true → n.val = v.val.length → ok0 = true ∧
        ∀ (j : Nat) (m2 f2 a2 : Std.U32) (fd : BeamcCore.Opt.ssa.FuncId), j0 ≤ j → v.val[j]? = some (m2, f2, a2, fd) →
          ¬ (m2 = m ∧ f2 = f ∧ a2 = ar) := by
  refine loop_ind _ (fun z => n.val - z.2.val) _ _ ?_
  rintro ⟨ok1, j⟩ ⟨hj0, hinv⟩
  dsimp only at hj0 hinv
  simp only [encode.verify.exports_certified_loop1_loop0.body]
  constructor
  · intro y hy hyt hn
    split at hy
    · obtain ⟨⟨_, _, _, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      obtain ⟨h0, h1⟩ := hinv hyt
      refine ⟨h0, fun j' m2 f2 a2 fd hj' hjv => ?_⟩
      have hjl := (List.getElem?_eq_some_iff.mp hjv).1
      exact h1 j' m2 f2 a2 fd hj' (by have : ¬ j.val < n.val := hge; omega) hjv
  · intro x' hx
    split at hx
    · rename_i hlt
      obtain ⟨⟨m2, f2, a2, fd⟩, hidx, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hjl, hjv⟩ := vidx hidx
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨j1, hj1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hj1v := add1_ok _ _ hj1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      have hlt' : j.val < n.val := hlt
      refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega⟩
      dsimp only
      intro hok2t
      have hkey : ok1 = true ∧ ¬ (m2 = m ∧ f2 = f ∧ a2 = ar) := by
        by_cases e1 : m2 = m <;> by_cases e2 : f2 = f <;> by_cases e3 : a2 = ar <;>
          simp only [e1, e2, e3, ite_true, ite_false] at hok2 <;>
          · have := Result.ok_injective hok2
            subst this
            first
              | exact ⟨hok2t, by simp [e1, e2, e3]⟩
              | exact absurd hok2t (by decide)
      obtain ⟨h0, h1⟩ := hinv hkey.1
      refine ⟨h0, fun j' m3 f3 a3 fd3 hj' hj'l hjv' => ?_⟩
      rw [hj1v] at hj'l
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj'l with hj'l | rfl
      · exact h1 j' m3 f3 a3 fd3 hj' hj'l hjv'
      · rw [List.getElem?_eq_getElem hjl, ← hjv] at hjv'
        have := Option.some.inj hjv'
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl, rfl, rfl⟩ := this
        exact hkey.2
    · cases Result.ok_injective hx

private theorem exp_loop (v : alloc.vec.Vec BeamcCore.Mach.mach.PhysMachFunction)
    (v1 : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa.FuncId))
    (nf n : Std.Usize) (ok0 : Bool) (hnf : nf.val = v.val.length) (hn : n.val = v1.val.length) :
    ∀ x y, (fun (z : Bool × Std.Usize) => z.1 = true → ok0 = true ∧
        (∀ (i : Nat) (m f ar : Std.U32) (fid : BeamcCore.Opt.ssa.FuncId), i < z.2.val → v1.val[i]? = some (m, f, ar, fid) →
          ∃ fn, v.val[fid.val]? = some fn ∧ fn.nparams = ar) ∧
        (∀ (i j : Nat) (m f ar : Std.U32) (fid : BeamcCore.Opt.ssa.FuncId) (m2 f2 a2 : Std.U32) (fid2 : BeamcCore.Opt.ssa.FuncId), i < z.2.val → i < j → v1.val[i]? = some (m, f, ar, fid) →
          v1.val[j]? = some (m2, f2, a2, fid2) → ¬ (m2 = m ∧ f2 = f ∧ a2 = ar))) x →
      loop (fun (z : Bool × Std.Usize) =>
        encode.verify.exports_certified_loop1.body v v1 nf n z.1 z.2) x = ok y →
      y = true → ok0 = true ∧
        (∀ (i : Nat) (m f ar : Std.U32) (fid : BeamcCore.Opt.ssa.FuncId), v1.val[i]? = some (m, f, ar, fid) →
          ∃ fn, v.val[fid.val]? = some fn ∧ fn.nparams = ar) ∧
        (∀ (i j : Nat) (m f ar : Std.U32) (fid : BeamcCore.Opt.ssa.FuncId) (m2 f2 a2 : Std.U32) (fid2 : BeamcCore.Opt.ssa.FuncId), i < j → v1.val[i]? = some (m, f, ar, fid) →
          v1.val[j]? = some (m2, f2, a2, fid2) → ¬ (m2 = m ∧ f2 = f ∧ a2 = ar)) := by
  refine loop_ind _ (fun z => n.val - z.2.val) _ _ ?_
  rintro ⟨ok1, i⟩ hinv
  dsimp only at hinv
  simp only [encode.verify.exports_certified_loop1.body]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨⟨_, _, _, _⟩, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · rename_i hge
      have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      have hge' : n.val ≤ i.val := by have : ¬ i.val < n.val := hge; omega
      obtain ⟨h0, h1, h2⟩ := hinv hyt
      refine ⟨h0, fun i' m f ar fid hi => h1 i' m f ar fid ?_ hi,
        fun i' j m f ar fid m2 f2 a2 fid2 hij hi => h2 i' j m f ar fid m2 f2 a2 fid2 ?_ hij hi⟩
      · have := (List.getElem?_eq_some_iff.mp hi).1; omega
      · have := (List.getElem?_eq_some_iff.mp hi).1; omega
  · intro x' hx
    split at hx
    · rename_i hlt
      obtain ⟨⟨m, f, ar, fid⟩, hidx, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨hil, hiv⟩ := vidx hidx
      obtain ⟨k, hk, hx⟩ := (bind_eq_ok _ _ _).mp hx
      simp only [lift, ok.injEq] at hk
      subst hk
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨j, hj, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨ok3, hok3, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i1, hi1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hjv := add1_ok _ _ hj
      have hi1v := add1_ok _ _ hi1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      have hlt' : i.val < n.val := hlt
      refine ⟨?_, by simp only; omega⟩
      dsimp only
      intro hok3t
      unfold encode.verify.exports_certified_loop1_loop0 at hok3
      obtain ⟨hok2t, hdup⟩ := dup_loop v1 n m f ar ok2 j.val (ok2, j) ok3
        ⟨le_rfl, fun _ => ⟨by assumption, fun j' _ _ _ _ h1 h2 => absurd h2 (by dsimp only; omega)⟩⟩ hok3 hok3t hn
      -- this row's function and arity
      have hrow : ok1 = true ∧ ∃ fn, v.val[fid.val]? = some fn ∧ fn.nparams = ar := by
        split at hok2
        · rename_i hkn
          obtain ⟨pmf, hpmf, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          obtain ⟨hkl, hkv⟩ := vidx hpmf
          by_cases hb : (pmf.nparams != ar) = true
          · rw [if_pos hb] at hok2
            have := Result.ok_injective hok2; subst this; cases hok2t
          · rw [if_neg hb] at hok2
            have := Result.ok_injective hok2; subst this
            refine ⟨hok2t, pmf, ?_, UScalar.eq_of_val_eq (by simpa using hb)⟩
            rw [← cast_val, List.getElem?_eq_getElem hkl, hkv]
        · have := Result.ok_injective hok2; subst this; cases hok2t
      obtain ⟨h0, h1, h2⟩ := hinv hrow.1
      have higet : v1.val[i.val]? = some (m, f, ar, fid) := by
        rw [List.getElem?_eq_getElem hil, hiv]
      refine ⟨h0, fun i' m' f' ar' fid' hi' hiv' => ?_,
        fun i' j' m' f' ar' fid' m2 f2 a2 fid2 hi' hij hiv' hjv' => ?_⟩
      · rw [hi1v] at hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
        · exact h1 i' m' f' ar' fid' hi' hiv'
        · rw [higet] at hiv'
          have := Option.some.inj hiv'
          simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, rfl, rfl, rfl⟩ := this
          exact hrow.2
      · rw [hi1v] at hi'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
        · exact h2 i' j' m' f' ar' fid' m2 f2 a2 fid2 hi' hij hiv' hjv'
        · rw [higet] at hiv'
          have := Option.some.inj hiv'
          simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, rfl, rfl, rfl⟩ := this
          exact hdup j' m2 f2 a2 fid2 (by omega) hjv'
    · cases Result.ok_injective hx

/-- **`verify_certified_exports`** (K2's `nativeMachEv_x86`'s `exports` input): when the certified build's validator
accepts, every selected function's id is its index, every export names a selected function whose
parameter count is the export's arity, and no two exports share a key `(module, function, arity)`
(`exports_certified`). -/
theorem verify_certified_exports (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    (∀ j (fn : BeamcCore.Mach.mach.PhysMachFunction), prog.functions.val[j]? = some fn → fn.id.val = j) ∧
    (∀ (i : Nat) (m f ar : Std.U32) (fid : BeamcCore.Opt.ssa.FuncId), prog.exports.val[i]? = some (m, f, ar, fid) →
      ∃ fn, prog.functions.val[fid.val]? = some fn ∧ fn.nparams = ar) ∧
    (∀ (i j : Nat) (m f ar : Std.U32) (fid fid2 : BeamcCore.Opt.ssa.FuncId), prog.exports.val[i]? = some (m, f, ar, fid) →
      prog.exports.val[j]? = some (m, f, ar, fid2) → i = j) := by
  unfold encode.verify.verify_encoded_layout_certified at h
  obtain ⟨⟨v0, pt, b⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨xb, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases xb
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨ib, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases ib
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨eb, heb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases eb
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  unfold encode.verify.exports_certified at heb
  obtain ⟨ok1, hok1, heb⟩ := (bind_eq_ok _ _ _).mp heb
  unfold encode.verify.exports_certified_loop1 at heb
  have hlenf : (alloc.vec.Vec.len prog.functions).val = prog.functions.val.length := by
    simp [alloc.vec.Vec.len]
  have hlene : (alloc.vec.Vec.len prog.exports).val = prog.exports.val.length := by
    simp [alloc.vec.Vec.len]
  obtain ⟨hok1t, hfn, hdup⟩ := exp_loop prog.functions prog.exports _ _ ok1 hlenf hlene
    (ok1, 0#usize) true (fun h => ⟨h, fun i _ _ _ _ hi => by simp at hi,
      fun i _ _ _ _ _ _ _ _ _ hi => by simp at hi⟩) heb rfl
  subst hok1t
  unfold encode.verify.exports_certified_loop0 at hok1
  have hids := ids_loop prog.functions _ (true, 0#usize) true
    (fun _ j _ hj => by simp at hj) hok1 rfl hlenf
  refine ⟨hids, hfn, fun i j m f ar fid fid2 hi hj => ?_⟩
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd ⟨rfl, rfl, rfl⟩ (hdup i j m f ar fid m f ar fid2 hij hi hj)
  · rfl
  · exact absurd ⟨rfl, rfl, rfl⟩ (hdup j i m f ar fid2 m f ar fid hij hj hi)

end BeamcProofs.EncodeVerify.Certified
