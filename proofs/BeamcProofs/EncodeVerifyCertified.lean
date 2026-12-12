/-
The certified build's validator (`encode::verify::verify_encoded_layout_certified`, V1b, with V5's
`NarrowKinds`): when it accepts, every step of the witness is one of the certified rules
(`STEP_OP`, `STEP_PRIM`, `STEP_RT`, `STEP_GROW_CALL`; no jump table), over exactly one Mach op,
with no outlined stub and no AArch64 frame-move outlining, and `verify_encoded_layout` accepted the
same witness. The theorems about the certified build need only those rules.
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
theorem row_true (v : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step)) (fi : Std.Usize)
    (ok0 : Bool) (h : encode.verify.verify_encoded_layout_certified_loop0_loop0 v ok0 fi 0#usize = ok true) :
    ok0 = true ∧ ∃ row, v.val[fi.val]? = some row ∧ ∀ s ∈ row.val, CertifiedStep s := by
  unfold encode.verify.verify_encoded_layout_certified_loop0_loop0 at h
  refine loop_ind _
    (fun (z : Bool × Std.Usize) =>
      (v.val[fi.val]?.map (fun r : alloc.vec.Vec encode.verify.Step => r.val.length)).getD 0 - z.2.val)
    (fun z => z.1 = true → ok0 = true ∧ ∀ row, v.val[fi.val]? = some row →
      ∀ j, j < z.2.val → ∀ (hl : j < row.val.length), CertifiedStep row.val[j])
    (fun b => b = true → ok0 = true ∧ ∃ row, v.val[fi.val]? = some row ∧
      ∀ s ∈ row.val, CertifiedStep s)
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
            exact step_ok s b i1 hb hi1 (by simpa only [Bool.and_eq_true] using hrest)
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
theorem all_true (w : encode.EncodeWitness)
    (v : alloc.vec.Vec (alloc.vec.Vec encode.verify.Step)) (pt : encode.prim_table.PrimTable)
    (b : Bool) (h : encode.verify.verify_encoded_layout_certified_loop0 w true 0#usize = ok (v, pt, b)) :
    v = w.steps ∧ pt = w.prims ∧
      (b = true → ∀ row ∈ w.steps.val, ∀ s ∈ row.val, CertifiedStep s) := by
  unfold encode.verify.verify_encoded_layout_certified_loop0 at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => w.steps.val.length - z.2.val)
    (fun z => z.1 = true → ∀ g, g < z.2.val → ∀ row, w.steps.val[g]? = some row →
      ∀ s ∈ row.val, CertifiedStep s)
    (fun r => r.1 = w.steps ∧ r.2.1 = w.prims ∧
      (r.2.2 = true → ∀ row ∈ w.steps.val, ∀ s ∈ row.val, CertifiedStep s))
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
        intro hok row hrow s hs
        obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hrow
        have hfi : w.steps.val.length ≤ fi.val := by
          have : ¬ fi.val < (alloc.vec.Vec.len w.steps).val := hge
          omega
        exact hinv hok g (by omega) _ (List.getElem?_eq_getElem hg) s hs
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
        obtain ⟨h0, r, hr, hall⟩ := row_true w.steps fi ok1 hok2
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
  obtain ⟨rfl, rfl, hb⟩ := all_true w v pt b hl
  cases b
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  · exact ⟨hb rfl, h⟩

end BeamcProofs.EncodeVerify.Certified
