/-
**CERT-RT-RELOCS** (E1, a general invariant of the certified build): when the certified build's
validator (`encode::verify::verify_encoded_layout_certified`) accepts `out`, every relocation of
`out` (`.text` and `.data.rel.ro`) names a symbol `out` defines or the symbol of one of the
certified runtime callees `CERTIFIED_RT_THUNKS` (`rt Yield`, `rt Raise`, `thunk applyMfaPacked`:
rows of `MachEv.abiTable` the certified row templates call; `grow` is out until `STACK-EXIT`). The
symbol of a callee is the encoder's own (`NativeThunk::func_symbol`, the one source of the names).
-/
import BeamcProofs.EncodeVerifyCertified

open Aeneas Aeneas.Std Result ControlFlow
set_option maxHeartbeats 1000000

namespace BeamcProofs.EncodeVerify.Relocs

open BeamcCore.Verify BeamcCore.Mach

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

/-- `nm` is the symbol of a certified runtime callee: the encoder's symbol
(`NativeThunk::func_symbol` of its reserved id) of one of `CERTIFIED_RT_THUNKS`. -/
def CertifiedRtName (nm : Str) : Prop :=
  ∃ (i : Std.Usize) (nt : abi_names.native_thunk.NativeThunk) (id : Std.U32) (symbol : Str),
    Array.index_usize encode.verify.CERTIFIED_RT_THUNKS i = ok nt ∧
    abi_names.native_thunk.NativeThunk.func_id nt = ok id ∧
    abi_names.native_thunk.NativeThunk.func_symbol id = ok (some symbol) ∧ symbol.val = nm.val

/-- `nm` is a symbol `out` defines. -/
def DefinedName (out : encode.CompiledProgram) (nm : Str) : Prop :=
  ∃ s ∈ out.symbols.val, ∃ n : Str, alloc.string.String.as_str s.name = ok n ∧ n.val = nm.val

/-- A relocation names a defined symbol or a certified runtime callee. -/
def RelocModeled (out : encode.CompiledProgram) (r : encode.Relocation) : Prop :=
  ∀ nm, alloc.string.String.as_str r.symbol = ok nm → DefinedName out nm ∨ CertifiedRtName nm

private theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  show (Slice.from v.val v.property).val = v.val
  rw [Slice.from_val]

private theorem str_eq_true {x y : Str} (h : Str.Insts.CoreCmpPartialEqStr.eq x y = ok true) :
    x.val = y.val := by
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, ok.injEq, beq_iff_eq] at h
  exact h

/-- `defined_symbol` returning `true`. -/
theorem defined_symbol_true (out : encode.CompiledProgram) (nm : Str)
    (h : encode.verify.defined_symbol out nm = ok true) : DefinedName out nm := by
  unfold encode.verify.defined_symbol encode.verify.defined_symbol_loop at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => out.symbols.val.length - z.2.val)
    (fun z => z.1 = true → DefinedName out nm) (fun y => y = true → DefinedName out nm) ?_
    (false, 0#usize) true (fun hf => by cases hf) h rfl
  rintro ⟨found, j⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [encode.verify.defined_symbol_loop.body]
  try dsimp only
  have hlen : (alloc.vec.Vec.len out.symbols).val = out.symbols.val.length := by simp [alloc.vec.Vec.len]
  constructor
  · intro y hy hyt
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      exact hinv hyt
  · intro x' hx
    split at hx
    · rename_i hlt
      have hjl : j.val < out.symbols.val.length := by rw [← hlen]; exact hlt
      obtain ⟨ds, hds, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨s, hs, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨found1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨j1, hj1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hj1v := add1_ok _ _ hj1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hf => ?_, by simp only; omega⟩
      have hdsv : ds = out.symbols.val[j.val] := by
        rw [alloc.vec.Vec.index_slice_index] at hds
        unfold alloc.vec.Vec.index_usize at hds
        have e : out.symbols[j.val]? = out.symbols.val[j.val]? := rfl
        rw [e, List.getElem?_eq_getElem hjl] at hds
        exact (Result.ok_injective hds).symm
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hf1
        subst hf1
        exact hinv hf
      · exact ⟨ds, by rw [hdsv]; exact List.mem_iff_getElem.mpr ⟨j.val, hjl, rfl⟩, s, hs, str_eq_true hb⟩
    · cases Result.ok_injective hx

/-- `certified_rt_symbol` returning `true`. -/
theorem certified_rt_symbol_true (nm : Str)
    (h : encode.verify.certified_rt_symbol nm = ok true) : CertifiedRtName nm := by
  unfold encode.verify.certified_rt_symbol encode.verify.certified_rt_symbol_loop at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => 3 - z.2.val)
    (fun z => z.1 = true → CertifiedRtName nm) (fun y => y = true → CertifiedRtName nm) ?_
    (false, 0#usize) true (fun hf => by cases hf) h rfl
  rintro ⟨found, i⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [encode.verify.certified_rt_symbol_loop.body]
  try dsimp only
  have hlen : (Slice.len (Array.to_slice encode.verify.CERTIFIED_RT_THUNKS)).val = 3 := by
    simp [Slice.len, Array.to_slice]
  constructor
  · intro y hy hyt
    simp only [lift, bind_ok] at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      exact hinv hyt
  · intro x' hx
    simp only [lift, bind_ok] at hx
    split at hx
    · rename_i hlt
      have hil : i.val < 3 := by rw [← hlen]; exact hlt
      obtain ⟨nt, hnt, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨id, hid, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨o, ho, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨found1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi3v := add1_ok _ _ hi3
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hf => ?_, by simp only; omega⟩
      cases o with
      | none =>
        simp only [ok.injEq] at hf1
        subst hf1
        exact hinv hf
      | some symbol =>
        obtain ⟨b, hb, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
        have := Result.ok_injective hf1
        subst this
        cases b
        · simp only [Bool.or_false] at hf
          exact hinv hf
        · exact ⟨i, nt, id, symbol, hnt, hid, ho, str_eq_true hb⟩
    · cases Result.ok_injective hx

/-- `relocs_modeled` returning `true`: every relocation of the slice is modelled. -/
theorem relocs_modeled_true (out : encode.CompiledProgram) (relocs : Slice encode.Relocation)
    (h : encode.verify.relocs_modeled out relocs = ok true) :
    ∀ r ∈ relocs.val, RelocModeled out r := by
  unfold encode.verify.relocs_modeled encode.verify.relocs_modeled_loop at h
  refine loop_ind _ (fun (z : Bool × Std.Usize) => relocs.val.length - z.2.val)
    (fun z => z.1 = true → ∀ k (hk : k < z.2.val) (hkl : k < relocs.val.length),
      RelocModeled out (relocs.val[k]'hkl))
    (fun y => y = true → ∀ r ∈ relocs.val, RelocModeled out r) ?_
    (true, 0#usize) true (fun _ k hk => absurd hk (by simp)) h rfl
  rintro ⟨ok1, k⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [encode.verify.relocs_modeled_loop.body]
  try dsimp only
  have hlen : (Slice.len relocs).val = relocs.val.length := by simp [Slice.len]
  constructor
  · intro y hy hyt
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
      have hk : relocs.val.length ≤ k.val := by
        have : ¬ k.val < (Slice.len relocs).val := hge
        omega
      intro r hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
      exact hinv hyt j (by omega) hj
  · intro x' hx
    split at hx
    · rename_i hlt
      have hkl : k.val < relocs.val.length := by rw [← hlen]; exact hlt
      obtain ⟨r, hr, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨nm, hname, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨k1, hk1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hk1v := add1_ok _ _ hk1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hok => ?_, by simp only; omega⟩
      have hrv : r = relocs.val[k.val] := by
        unfold Slice.index_usize at hr
        split at hr
        · simp at hr
        · rename_i y hy
          simp at hr
          subst hr
          rw [show relocs[k]? = relocs.val[k.val]? from rfl, List.getElem?_eq_getElem hkl] at hy
          exact (Option.some.inj hy).symm
      have here : RelocModeled out r := by
        intro n hn
        rw [hname] at hn
        obtain rfl := Result.ok_injective hn
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hok2
          obtain ⟨b1, hb1, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hok2
            subst hok2; cases hok
          · exact .inr (certified_rt_symbol_true _ hb1)
        · exact .inl (defined_symbol_true out _ hb)
      have hok1 : ok1 = true := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hok2
          obtain ⟨b1, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
          cases b1
          · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hok2
            subst hok2; cases hok
          · simp only [↓reduceIte, ok.injEq] at hok2
            exact hok2.trans hok
        · simp only [↓reduceIte, ok.injEq] at hok2
          exact hok2.trans hok
      intro j hj hjl
      rw [hk1v] at hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact hinv hok1 j hj hjl
      · rw [← hrv]; exact here
    · cases Result.ok_injective hx

/-- **CERT-RT-RELOCS at the validator**: when the certified build's validator accepts `out`, every
`.text` and `.data.rel.ro` relocation of `out` names a symbol `out` defines or a certified runtime
callee. -/
theorem verify_certified_relocs (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    ∀ r ∈ out.relocs.val ++ out.relro_relocs.val, RelocModeled out r := by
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
  obtain ⟨eb, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases eb
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  obtain ⟨rb, hrb, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rb
  · exfalso
    obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
  unfold encode.verify.runtime_relocs_modeled at hrb
  obtain ⟨b1, hb1, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
  obtain ⟨b2, hb2, hrb⟩ := (bind_eq_ok _ _ _).mp hrb
  have hand := Result.ok_injective hrb
  simp only [Bool.and_eq_true] at hand
  obtain ⟨rfl, rfl⟩ := hand
  have h1 := relocs_modeled_true out _ hb1
  have h2 := relocs_modeled_true out _ hb2
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact h1 r (by rw [deref_val]; exact hr)
  · exact h2 r (by rw [deref_val]; exact hr)

end BeamcProofs.EncodeVerify.Relocs
