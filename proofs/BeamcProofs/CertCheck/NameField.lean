import BeamcProofs.CertCheck.Region
import BeamcProofs.Opt.EscapeLoop

/-!
# A field of a term becomes a base (`is_field`, `name_field`)

`branch_facts` records the tag of a word `x` read this epoch from a field of an object a term names; before it does,
`name_field` adds `x` to `st.terms`, if no fact is about `x` yet. Here is what the two functions answer, over the checker
alone; `FieldVal` says what the field's word represents.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.NameField

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Opt.Escape (loop_success)
open BeamcProofs.CertCheck.MemReadSem (get_ok)
open BeamcProofs.CertCheck.Region (TermWord regionAt_cases region_of_eq)

/-- **`is_field`**: a load of the current epoch at a word of a term's object that is not a boxed object's header. -/
theorem isField_cases {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {x : U32}
    (h : certcheck_mach.is_field ar st x = ok true) :
    ∃ a b k, ar.nodes.val[x.val]? = some (.Load a st.epoch) ∧ certcheck_mach.base_off ar a = ok (b, k) ∧
      k ≠ (-2)#i64 ∧ TermWord b k 8#u8 st := by
  unfold certcheck_mach.is_field at h
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  have hn' := get_ok hn
  cases n
  case Load a e =>
    obtain ⟨⟨b, k⟩, hb, h⟩ := (bind_eq_ok _ _ _).mp h
    change (if e = st.epoch then (if (k != (-2)#i64) = true then
      Aeneas.Std.bind (certcheck_mach.region_of ar st a 8#u8) (fun i => ok (decide (i = certcheck_mach.RG_HEAP)))
      else ok false) else ok false) = ok true at h
    by_cases he : e = st.epoch
    swap
    · rw [if_neg he] at h
      cases Result.ok_injective h
    rw [if_pos he] at h
    by_cases hk : (k != (-2)#i64) = true
    swap
    · rw [if_neg hk] at h
      cases Result.ok_injective h
    rw [if_pos hk] at h
    obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
    have er : r = certcheck_mach.RG_HEAP := of_decide_eq_true (Result.ok_injective h)
    subst er
    rw [region_of_eq] at hr
    obtain ⟨⟨b', k'⟩, hb', hr⟩ := (bind_eq_ok _ _ _).mp hr
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Result.ok_injective (hb.symm.trans hb'))
    subst e1 e2
    obtain ⟨n1, -, hr⟩ := (bind_eq_ok _ _ _).mp hr
    have ne : ∀ {r1 r2 : U8}, r1.val ≠ r2.val → r1 ≠ r2 := fun h e => h (congrArg _ e)
    refine ⟨a, b, k, by rw [← he]; exact hn', hb, by simpa using hk, ?_⟩
    rcases regionAt_cases hr (ne (by unfold certcheck_mach.RG_HEAP certcheck_mach.RG_NONE; decide)) with
      ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, -, ⟨e, -⟩ | ⟨-, tw⟩⟩ | ⟨-, -, -, e, -⟩
    · exact absurd e (ne (by unfold certcheck_mach.RG_HEAP certcheck_mach.RG_STACK; decide))
    · exact absurd e (ne (by unfold certcheck_mach.RG_HEAP certcheck_mach.RG_CTX; decide))
    · exact absurd e (ne (by unfold certcheck_mach.RG_HEAP certcheck_mach.RG_ALLOC; decide))
    · exact tw
    · exact absurd e (ne (by unfold certcheck_mach.RG_HEAP certcheck_mach.RG_CURSOR; decide))
  all_goals cases Result.ok_injective h

/-! ## No fact is about a node -/

/-- The body of `has_tag`'s and `has_size`'s loop. -/
def scanBody {β : Type} (xs : Slice (U32 × β)) (x : U32) (i : Usize) (found : Bool) :
    Result (ControlFlow (Usize × Bool) Bool) := do
  let i1 := Slice.len xs
  if i < i1
  then
    if found
    then ok (done found)
    else
      let (i2, _) ← Slice.index_usize xs i
      let i3 ← i + 1#usize
      ok (cont (i3, i2 = x))
  else ok (done found)

theorem scan_false {β : Type} {xs : Slice (U32 × β)} {x : U32}
    (h : loop (fun p : Usize × Bool => scanBody xs x p.1 p.2) (0#usize, false) = ok false) :
    ∀ e ∈ xs.val, e.1 ≠ x := by
  refine loop_success (fun p : Usize × Bool => scanBody xs x p.1 p.2)
    (fun p => p.2 = false → ∀ j (hj : j < xs.val.length), j < p.1.val → xs.val[j].1 ≠ x)
    (fun b => b = false → ∀ e ∈ xs.val, e.1 ≠ x) ?_ ?_ (0#usize, false) false (fun _ j _ hj => by simp at hj) h rfl
  · rintro ⟨i, f⟩ ⟨i', f'⟩ inv step hf'
    unfold scanBody at step
    dsimp only at step inv hf' ⊢
    split at step
    swap
    · cases Result.ok_injective step
    split at step
    · cases Result.ok_injective step
    rename_i hf
    obtain ⟨⟨y, z⟩, hy, step⟩ := (bind_eq_ok _ _ _).mp step
    obtain ⟨i3, hi3, step⟩ := (bind_eq_ok _ _ _).mp step
    have e := Result.ok_injective step
    simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨hl, hyv⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hy
    have hi : i3.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [hi3] at this
      simp at this
      omega
    intro j hj lt
    by_cases ej : j = i.val
    · subst ej
      rw [← hyv]
      simpa using hf'
    · exact inv (by simpa using hf) j hj (by omega)
  · rintro ⟨i, f⟩ b inv step hb e he
    unfold scanBody at step
    dsimp only at step inv
    split at step
    · split at step
      · rename_i hf
        cases Result.ok_injective step
        rw [hb] at hf
        cases hf
      · obtain ⟨⟨y, z⟩, -, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i3, -, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
    · rename_i hi
      cases Result.ok_injective step
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      refine inv hb j hj ?_
      have : ¬ i.val < xs.val.length := by simpa [Slice.len] using hi
      omega

theorem hasTag_false {xs : Slice (U32 × U64)} {x : U32} (h : certcheck_mach.has_tag xs x = ok false) :
    ∀ e ∈ xs.val, e.1 ≠ x := scan_false h

theorem hasSize_false {xs : Slice (U32 × I64)} {x : U32} (h : certcheck_mach.has_size xs x = ok false) :
    ∀ e ∈ xs.val, e.1 ≠ x := scan_false h

/-! ## The terms after `name_field` -/

/-- `tm` is `st.terms`, or that and one more node: a field of a term's object, which no fact of `st` is about. -/
def Grown (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState) (tm : alloc.vec.Vec U32) : Prop :=
  tm = st.terms ∨ ∃ x, tm.val = st.terms.val ++ [x] ∧ certcheck_mach.is_field ar st x = ok true ∧
    (∀ e ∈ st.tags.val, e.1 ≠ x) ∧ ∀ e ∈ st.sizes.val, e.1 ≠ x

/-- **`name_field`** changes only the terms. -/
theorem nameField_grown {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState} {x : U32}
    (h : certcheck_mach.name_field ar st x = ok st') :
    ∃ tm, st' = { st with terms := tm } ∧ (tm = st.terms ∨ tm.val = st.terms.val ++ [x] ∧
      certcheck_mach.is_field ar st x = ok true ∧ (∀ e ∈ st.tags.val, e.1 ≠ x) ∧ ∀ e ∈ st.sizes.val, e.1 ≠ x) := by
  have triv : ok st = ok st' → ∃ tm, st' = { st with terms := tm } ∧ (tm = st.terms ∨
      tm.val = st.terms.val ++ [x] ∧ certcheck_mach.is_field ar st x = ok true ∧
      (∀ e ∈ st.tags.val, e.1 ≠ x) ∧ ∀ e ∈ st.sizes.val, e.1 ≠ x) :=
    fun e => ⟨st.terms, (Result.ok_injective e).symm, .inl rfl⟩
  unfold certcheck_mach.name_field at h
  obtain ⟨b, hb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases b
  · exact triv h
  simp only [↓reduceIte] at h
  obtain ⟨b1, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact triv h
  obtain ⟨b2, h2, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact triv h
  rename_i n2
  obtain ⟨b3, h3, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact triv h
  rename_i n3
  obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl : b2 = false := by simpa using n2
  obtain rfl : b3 = false := by simpa using n3
  exact ⟨v, (Result.ok_injective h).symm, .inr ⟨BeamcProofs.Ssa.push_ok _ _ _ hv, hb,
    by simpa [BeamcProofs.Ssa.deref_val] using hasTag_false h2,
    by simpa [BeamcProofs.Ssa.deref_val] using hasSize_false h3⟩⟩

section Grown
variable {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {tm : alloc.vec.Vec U32}

/-- The old terms stay. -/
theorem Grown.old (h : Grown ar st tm) : ∀ t ∈ st.terms.val, t ∈ tm.val := by
  rcases h with rfl | ⟨x, e, -⟩
  · exact fun _ h => h
  · exact fun t ht => by rw [e]; exact List.mem_append_left _ ht

/-- A term that was none is the field. -/
theorem Grown.new (h : Grown ar st tm) {t : U32} (ht : t ∈ tm.val) (no : t ∉ st.terms.val) :
    certcheck_mach.is_field ar st t = ok true ∧ (∀ e ∈ st.tags.val, e.1 ≠ t) ∧ ∀ e ∈ st.sizes.val, e.1 ≠ t := by
  rcases h with rfl | ⟨x, e, h⟩
  · exact absurd ht no
  · rw [e] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact absurd ht no
    · rw [List.mem_singleton.mp ht]; exact h

/-- The terms are nodes of the arena, if they were. -/
theorem Grown.below (h : Grown ar st tm) (old : ∀ t ∈ st.terms.val, t.val < ar.nodes.val.length) :
    ∀ t ∈ tm.val, t.val < ar.nodes.val.length := by
  intro t ht
  by_cases hm : t ∈ st.terms.val
  · exact old t hm
  · obtain ⟨a, _, _, hn, -⟩ := isField_cases (h.new ht hm).1
    exact (List.getElem?_eq_some_iff.mp hn).1

end Grown

end BeamcProofs.CertCheck.NameField
