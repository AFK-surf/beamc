/-
**CERT-RT-RELOCS** (E1, a general invariant of the certified build): when the certified build's
validator (`encode::verify::verify_encoded_layout_certified`) accepts `out`, every relocation of
`out` (`.text` and `.data.rel.ro`) names a symbol `out` defines or the symbol of one of the
certified runtime callees, the admitted rows of the runtime-entry table
`mach_verify::linear::table::RT_ENTRIES` (`certifiedRtName_fourteen` lists them; `grow` among them since
`STACK-EXIT` closed, `GcAlloc` since `GCALLOC-NOT-INSTANTIATED` closed, `BifCmp`, `MakeFun`, `ApplyFun`, `Prim`, `ApplyMfa`, `BifAdd`, `BifSub` and `Send` the last), rows of `MachEv.abiTable`. The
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

private theorem u32_max_val : U32.max = 4294967295 := by simp [U32.max, U32.numBits]

private theorem add1_u32 (k k1 : Std.U32) (h : k + 1#u32 = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#u32
  rw [h] at this; simp at this; simpa using this.2.1

/-- `nm` is the symbol of a certified runtime callee: the encoder's symbol
(`NativeThunk::func_symbol` of its reserved id) of an admitted row of `RT_ENTRIES`. -/
def CertifiedRtName (nm : Str) : Prop :=
  ∃ (a : Array mach_verify.linear.table.RtEntry 20#usize) (i : Std.Usize)
    (e : mach_verify.linear.table.RtEntry) (id : Std.U32) (symbol : Str),
    mach_verify.linear.table.RT_ENTRIES = ok a ∧ Array.index_usize a i = ok e ∧
    e.admitted = true ∧
    abi_names.native_thunk.NativeThunk.func_id e.key = ok id ∧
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
  refine loop_ind _ (fun (z : Bool × Std.Usize) => 20 - z.2.val)
    (fun z => z.1 = true → CertifiedRtName nm) (fun y => y = true → CertifiedRtName nm) ?_
    (false, 0#usize) true (fun hf => by cases hf) h rfl
  rintro ⟨found, i⟩ hinv
  dsimp only at hinv
  dsimp only
  simp only [encode.verify.certified_rt_symbol_loop.body]
  try dsimp only
  have hlen : ∀ a : Array mach_verify.linear.table.RtEntry 20#usize,
      (Slice.len (Array.to_slice a)).val = 20 := by
    intro a; simp [Slice.len, Array.to_slice]
  constructor
  · intro y hy hyt
    obtain ⟨a, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
    simp only [lift, bind_ok] at hy
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      cases Result.ok_injective hy
    · have hy' := Result.ok_injective hy
      simp only [done.injEq] at hy'
      subst hy'
      exact hinv hyt
  · intro x' hx
    obtain ⟨a, ha, hx⟩ := (bind_eq_ok _ _ _).mp hx
    simp only [lift, bind_ok] at hx
    split at hx
    · rename_i hlt
      have hil : i.val < 20 := by rw [← hlen a]; exact hlt
      obtain ⟨e, he, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨found1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i3, hi3, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi3v := add1_ok _ _ hi3
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hf => ?_, by simp only; omega⟩
      by_cases hadm : e.admitted = true
      · rw [if_pos hadm] at hf1
        obtain ⟨id, hid, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
        obtain ⟨o, ho, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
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
          · exact ⟨a, i, e, id, symbol, ha, he, hadm, hid, ho, str_eq_true hb⟩
      · rw [if_neg hadm] at hf1
        have := Result.ok_injective hf1
        subst this
        exact hinv hf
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

/-- No symbol `out` defines carries a native thunk's name (`func_symbol` of any id). -/
def NoThunkNames (out : encode.CompiledProgram) : Prop :=
  ∀ s ∈ out.symbols.val, ∀ n : Str, alloc.string.String.as_str s.name = ok n →
    ∀ (id : Std.U32) (S : Str), abi_names.native_thunk.NativeThunk.func_symbol id = ok (some S) →
      S.val ≠ n.val

private theorem str_eq_false {x y : Str} (h : Str.Insts.CoreCmpPartialEqStr.eq x y = ok false) :
    x.val ≠ y.val := by
  simp only [Str.Insts.CoreCmpPartialEqStr.eq, ok.injEq, beq_eq_false_iff_ne] at h
  exact h

/-- Below the reserved ids `func_symbol` names nothing. -/
private theorem func_symbol_below {first id : Std.U32}
    (hfirst : abi_names.native_thunk.NativeThunk.FIRST_FUNC_ID = ok first) (lt : id.val < first.val) :
    abi_names.native_thunk.NativeThunk.func_symbol id = ok none := by
  unfold abi_names.native_thunk.NativeThunk.func_symbol
  rw [hfirst, bind_ok, if_pos (by scalar_tac)]

/-- `thunk_name` returning `false`: `nm` is no native thunk's name. -/
theorem thunk_name_false (nm : Str) (h : encode.verify.thunk_name nm = ok false) :
    ∀ (id : Std.U32) (S : Str), abi_names.native_thunk.NativeThunk.func_symbol id = ok (some S) →
      S.val ≠ nm.val := by
  unfold encode.verify.thunk_name at h
  obtain ⟨first, hfirst, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold encode.verify.thunk_name_loop at h
  have hmax : core.num.U32.MAX.val = U32.max := by
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  have key := loop_ind _
    (fun (z : Bool × Std.U32 × Bool) => if z.2.2 then U32.max + 1 - z.2.1.val else 0)
    (fun z => z.1 = false → first.val ≤ z.2.1.val ∧ ∀ j : Std.U32, first.val ≤ j.val →
      (z.2.2 = true → j.val < z.2.1.val) → ∀ S, abi_names.native_thunk.NativeThunk.func_symbol j = ok (some S) →
        S.val ≠ nm.val)
    (fun y => y = false → ∀ j : Std.U32, first.val ≤ j.val →
      ∀ S, abi_names.native_thunk.NativeThunk.func_symbol j = ok (some S) → S.val ≠ nm.val) ?_
    (false, first, true) false
    (fun _ => ⟨le_refl _, fun j hj hlt => absurd (hlt rfl) (by dsimp only; omega)⟩) h rfl
  · intro id S hS
    by_cases lt : id.val < first.val
    · rw [func_symbol_below hfirst lt] at hS; simp at hS
    · exact key id (by omega) S hS
  rintro ⟨found, id, more⟩ hinv
  dsimp only at hinv
  simp only [encode.verify.thunk_name_loop.body]
  try dsimp only
  constructor
  · intro y hy hyf
    cases more
    · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, done.injEq] at hy
      subst hy
      obtain ⟨_, inv⟩ := hinv hyf
      exact fun j hj => inv j hj (fun h => by cases h)
    · simp only [↓reduceIte] at hy
      obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
      split at hy
      · cases Result.ok_injective hy
      · obtain ⟨_, _, hy⟩ := (bind_eq_ok _ _ _).mp hy
        cases Result.ok_injective hy
  · intro x' hx
    cases more
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx
      cases Result.ok_injective hx
    simp only [↓reduceIte] at hx
    obtain ⟨o, ho, hx⟩ := (bind_eq_ok _ _ _).mp hx
    obtain ⟨found1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
    -- the current id is checked when `found1` stays false
    have here : found1 = false → found = false ∧ ∀ S, o = some S → S.val ≠ nm.val := by
      intro h1
      cases o with
      | none =>
        try dsimp only at hf1
        have e := Result.ok_injective hf1
        subst e
        exact ⟨h1, fun S hS => by simp at hS⟩
      | some sym =>
        try dsimp only at hf1
        obtain ⟨b, hb, hf1⟩ := (bind_eq_ok _ _ _).mp hf1
        have e := Result.ok_injective hf1
        subst e
        simp only [Bool.or_eq_false_iff] at h1
        obtain ⟨rfl, rfl⟩ := h1
        refine ⟨rfl, fun S hS => ?_⟩
        obtain rfl := Option.some.inj hS
        exact str_eq_false hb
    have bound : id.val ≤ U32.max := by
      have h := id.hmax
      change id.val < 2 ^ 32 at h
      rw [u32_max_val]
      omega
    split at hx
    · rename_i heq
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun h1 => ?_, by first | (simp; done) | (simp; exact bound) | (simp; omega)⟩
      obtain ⟨hf, cur⟩ := here h1
      obtain ⟨hle, inv⟩ := hinv hf
      have idmax : id.val = U32.max := by rw [heq]; exact hmax
      refine ⟨hle, fun j hj _ S hS => ?_⟩
      by_cases hlt : j.val < id.val
      · exact inv j hj (fun _ => hlt) S hS
      · have jb : j.val ≤ U32.max := by
          have h := j.hmax
          change j.val < 2 ^ 32 at h
          rw [u32_max_val]
          omega
        have je : j = id := UScalar.eq_of_val_eq (by omega)
        subst je
        rw [ho] at hS
        exact cur S (Result.ok_injective hS)
    · rename_i hne
      obtain ⟨id1, hid1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hid1v := add1_u32 _ _ hid1
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      have idlt : id.val < U32.max := by
        have : id.val ≠ core.num.U32.MAX.val := fun e => hne (UScalar.eq_of_val_eq e)
        omega
      refine ⟨fun h1 => ?_, by simp; omega⟩
      obtain ⟨hf, cur⟩ := here h1
      obtain ⟨hle, inv⟩ := hinv hf
      refine ⟨by dsimp only; omega, fun j hj hlt S hS => ?_⟩
      have hlt' := hlt rfl
      dsimp only at hlt'
      by_cases hj' : j.val < id.val
      · exact inv j hj (fun _ => hj') S hS
      · have je : j = id := UScalar.eq_of_val_eq (by omega)
        subst je
        rw [ho] at hS
        exact cur S (Result.ok_injective hS)

/-- `defines_thunk_name` returning `false`: `NoThunkNames out`. -/
theorem defines_thunk_name_false (out : encode.CompiledProgram)
    (h : encode.verify.defines_thunk_name out = ok false) : NoThunkNames out := by
  unfold encode.verify.defines_thunk_name encode.verify.defines_thunk_name_loop at h
  have key := loop_ind _ (fun (z : Bool × Std.Usize) => out.symbols.val.length - z.2.val)
    (fun z => z.1 = false → ∀ k (hk : k < z.2.val) (hkl : k < out.symbols.val.length),
      ∀ n : Str, alloc.string.String.as_str (out.symbols.val[k]'hkl).name = ok n → encode.verify.thunk_name n = ok false)
    (fun y => y = false → ∀ k (hkl : k < out.symbols.val.length),
      ∀ n : Str, alloc.string.String.as_str (out.symbols.val[k]'hkl).name = ok n → encode.verify.thunk_name n = ok false) ?_
    (false, 0#usize) false (fun _ k hk => absurd hk (by simp)) h rfl
  · intro s hs n hn id S hS
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
    exact thunk_name_false n (key k hk n hn) id S hS
  rintro ⟨found, i⟩ hinv
  dsimp only at hinv
  simp only [encode.verify.defines_thunk_name_loop.body]
  try dsimp only
  have hlen : (alloc.vec.Vec.len out.symbols).val = out.symbols.val.length := by simp [alloc.vec.Vec.len]
  constructor
  · intro y hy hyf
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
      have hk : out.symbols.val.length ≤ i.val := by
        have : ¬ i.val < (alloc.vec.Vec.len out.symbols).val := hge
        omega
      exact fun k hkl => hinv hyf k (by omega) hkl
  · intro x' hx
    split at hx
    · rename_i hlt
      have hil : i.val < out.symbols.val.length := by rw [← hlen]; exact hlt
      obtain ⟨ds, hds, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨sn, hsn, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨b, hb, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨found1, hf1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hi2v := add1_ok _ _ hi2
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨fun hf => ?_, by simp only; omega⟩
      have hdsv : ds = out.symbols.val[i.val] := by
        rw [alloc.vec.Vec.index_slice_index] at hds
        unfold alloc.vec.Vec.index_usize at hds
        have e : out.symbols[i.val]? = out.symbols.val[i.val]? := rfl
        rw [e, List.getElem?_eq_getElem hil] at hds
        exact (Result.ok_injective hds).symm
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hf1
        subst hf1
        intro k hk hkl n hn
        rw [hi2v] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        · exact hinv hf k hk hkl n hn
        · rw [← hdsv, hsn] at hn
          obtain rfl := Result.ok_injective hn
          exact hb
      · simp only [↓reduceIte, ok.injEq] at hf1
        subst hf1; cases hf
    · cases Result.ok_injective hx

/-- The certified validator accepting: `runtime_relocs_modeled out` held. -/
theorem verify_certified_runtime (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    encode.verify.runtime_relocs_modeled out = ok true := by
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
  exact hrb

/-- `runtime_relocs_modeled` returning `true`, unpacked. -/
theorem runtime_relocs_modeled_true (out : encode.CompiledProgram)
    (h : encode.verify.runtime_relocs_modeled out = ok true) :
    (∀ r ∈ out.relocs.val ++ out.relro_relocs.val, RelocModeled out r) ∧ NoThunkNames out ∧
      encode.verify.relocs_disjoint out = ok true := by
  unfold encode.verify.runtime_relocs_modeled at h
  obtain ⟨b1, hb1, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b2, hb2, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b3, hb3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b4, hb4, h⟩ := (bind_eq_ok _ _ _).mp h
  have hand := Result.ok_injective h
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> (try simp at hand)
  have h1 := relocs_modeled_true out _ hb1
  have h2 := relocs_modeled_true out _ hb2
  refine ⟨fun r hr => ?_, defines_thunk_name_false out hb3, hb4⟩
  rcases List.mem_append.mp hr with hr | hr
  · exact h1 r (by rw [deref_val]; exact hr)
  · exact h2 r (by rw [deref_val]; exact hr)

/-- **CERT-RT-RELOCS at the validator**: when the certified build's validator accepts `out`, every
`.text` and `.data.rel.ro` relocation of `out` names a symbol `out` defines or a certified runtime
callee. -/
theorem verify_certified_relocs (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    ∀ r ∈ out.relocs.val ++ out.relro_relocs.val, RelocModeled out r :=
  (runtime_relocs_modeled_true out (verify_certified_runtime prog out w x h)).1

/-- **No thunk-named program symbol at the validator** (G4-try's `certified_rtCalls`): when the
certified validator accepts `out`, no symbol `out` defines carries a native thunk's name, so a
relocation against a thunk's name is never a `DefinedName`. -/
theorem verify_certified_noThunkNames (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) : NoThunkNames out :=
  (runtime_relocs_modeled_true out (verify_certified_runtime prog out w x h)).2.1

/-- A relocation's patch window (`reloc_width`): eight bytes for `Abs64`, four otherwise. -/
def relocW (r : encode.Relocation) : Nat :=
  match r.kind with
  | .Abs64 => 8
  | _ => 4

/-- **The `.text` relocations' windows are in offset order and disjoint** (`relocs_disjoint`):
each one ends at or before the offset of every later one. -/
def RelocsDisjoint (rs : List encode.Relocation) : Prop :=
  ∀ i j (hij : i < j) (hj : j < rs.length),
    (rs[i]'(by omega)).offset.val + relocW (rs[i]'(by omega)) ≤ rs[j].offset.val

private theorem relocs_get {out : encode.CompiledProgram} {k : Std.Usize} {r : encode.Relocation}
    (hk : k.val < out.relocs.val.length)
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice encode.Relocation) out.relocs k = ok r) :
    r = out.relocs.val[k.val] := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  have e : out.relocs[k.val]? = out.relocs.val[k.val]? := rfl
  rw [e, List.getElem?_eq_getElem hk] at h
  exact (Result.ok_injective h).symm

private theorem cast_u64 (x : Std.U32) : (UScalar.cast .U64 x).val = x.val := by simp

private theorem reloc_width_relocW {out : encode.CompiledProgram} {k : Std.Usize} {wd : Std.Usize}
    (hk : k.val < out.relocs.val.length) (h : encode.verify.reloc_width out k = ok wd) :
    wd.val = relocW out.relocs.val[k.val] := by
  unfold encode.verify.reloc_width at h
  obtain ⟨r, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  have hr' := relocs_get hk hr
  subst hr'
  unfold relocW
  split at h <;> rename_i heq <;> cases Result.ok_injective h <;> simp [heq]

/-- `relocs_disjoint` returning `true`: every relocation's window ends at or before the next one's
offset. -/
theorem relocs_disjoint_adj (out : encode.CompiledProgram)
    (h : encode.verify.relocs_disjoint out = ok true) :
    ∀ k (hk : k + 1 < out.relocs.val.length),
      (out.relocs.val[k]'(by omega)).offset.val + relocW (out.relocs.val[k]'(by omega)) ≤
        (out.relocs.val[k + 1]).offset.val := by
  unfold encode.verify.relocs_disjoint encode.verify.relocs_disjoint_loop at h
  have hlen : (alloc.vec.Vec.len out.relocs).val = out.relocs.val.length := by simp [alloc.vec.Vec.len]
  refine loop_ind _ (fun (z : Bool × Std.Usize) => out.relocs.val.length + 1 - z.2.val)
    (fun z => 1 ≤ z.2.val ∧ (z.1 = true → ∀ k (hk : k + 1 < out.relocs.val.length), k + 1 < z.2.val →
      (out.relocs.val[k]'(by omega)).offset.val + relocW (out.relocs.val[k]'(by omega)) ≤
        (out.relocs.val[k + 1]).offset.val))
    (fun y => y = true → ∀ k (hk : k + 1 < out.relocs.val.length),
      (out.relocs.val[k]'(by omega)).offset.val + relocW (out.relocs.val[k]'(by omega)) ≤
        (out.relocs.val[k + 1]).offset.val) ?_
    (true, 1#usize) true ⟨by simp, fun _ k hk hk1 => absurd hk1 (by simp)⟩ h rfl
  rintro ⟨okb, i⟩ ⟨hi1, hinv⟩
  dsimp only at hi1 hinv
  simp only [encode.verify.relocs_disjoint_loop.body]
  constructor
  · intro y hy hyt k hk
    split at hy
    · obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
      obtain ⟨_, -, hy⟩ := (bind_eq_ok _ _ _).mp hy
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
      have : out.relocs.val.length ≤ i.val := by
        have := hlen; simp only [not_lt] at hge
        have h2 : (alloc.vec.Vec.len out.relocs).val ≤ i.val := hge
        omega
      exact hinv hyt k hk (by omega)
  · intro x' hx
    split at hx
    · rename_i hlt
      have hil : i.val < out.relocs.val.length := by rw [← hlen]; exact hlt
      obtain ⟨i2, hi2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have vi2 : i2.val = i.val - 1 := by
        have := UScalar.sub_equiv i 1#usize; rw [hi2] at this; simp at this; omega
      have hr2 : i2.val < out.relocs.val.length := by omega
      obtain ⟨r, hr, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hr' := relocs_get hr2 hr
      subst hr'
      try simp only [lift, bind_ok] at hx
      obtain ⟨i4, hi4, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have vi4 := reloc_width_relocW hr2 hi4
      try simp only [lift, bind_ok] at hx
      obtain ⟨e, he, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have ve : e.val = (out.relocs.val[i2.val]).offset.val + i4.val := by
        have := UScalar.add_equiv (UScalar.cast .U64 (out.relocs.val[i2.val]).offset)
          (UScalar.cast .U64 i4)
        rw [he] at this; simp only [cast_u64] at this; simp at this; omega
      obtain ⟨r1, hr1, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have hr1' := relocs_get hil hr1
      subst hr1'
      try simp only [lift, bind_ok] at hx
      obtain ⟨ok2, hok2, hx⟩ := (bind_eq_ok _ _ _).mp hx
      obtain ⟨i7, hi7, hx⟩ := (bind_eq_ok _ _ _).mp hx
      have vi7 : i7.val = i.val + 1 := by
        have := UScalar.add_equiv i 1#usize; rw [hi7] at this; simp at this; omega
      have hx' := Result.ok_injective hx
      simp only [cont.injEq] at hx'
      subst hx'
      refine ⟨⟨by simp only; omega, fun hok k hk hk1 => ?_⟩, by simp only; omega⟩
      dsimp only at hok hk1
      split at hok2
      · cases Result.ok_injective hok2; simp at hok
      · rename_i hnot
        cases Result.ok_injective hok2
        rcases Nat.lt_or_ge (k + 1) i.val with hlt' | hge'
        · exact hinv hok k hk hlt'
        · have hk' : k = i2.val := by omega
          subst hk'
          have hi2' : i2.val + 1 = i.val := by omega
          simp only [gt_iff_lt, not_lt] at hnot
          have hle : e.val ≤ (UScalar.cast .U64 (out.relocs.val[i.val]).offset).val := hnot
          rw [cast_u64] at hle
          have : (out.relocs.val[i2.val + 1]) = out.relocs.val[i.val] := by simp only [hi2']
          rw [this, ← vi4]
          omega
    · simp at hx

/-- Adjacent windows in order give every pair in order (`RelocsDisjoint`). -/
theorem relocsDisjoint_of_adj {rs : List encode.Relocation}
    (h : ∀ k (hk : k + 1 < rs.length),
      (rs[k]'(by omega)).offset.val + relocW (rs[k]'(by omega)) ≤ (rs[k + 1]).offset.val) :
    RelocsDisjoint rs := by
  intro i j hij hj
  induction j, hij using Nat.le_induction with
  | base => exact h i hj
  | succ j hij ih =>
    have := h j hj
    have := ih (by omega)
    have : 0 ≤ relocW (rs[j]'(by omega)) := Nat.zero_le _
    omega

/-- **The certified validator accepting**: the `.text` relocations' windows are in order and
disjoint. -/
theorem verify_certified_relocsDisjoint (prog : BeamcCore.Mach.mach.PhysMachProgram)
    (out : encode.CompiledProgram) (w : encode.EncodeWitness) (x)
    (h : encode.verify.verify_encoded_layout_certified prog out w = ok (.Ok x)) :
    RelocsDisjoint out.relocs.val :=
  relocsDisjoint_of_adj (relocs_disjoint_adj out
    (runtime_relocs_modeled_true out (verify_certified_runtime prog out w x h)).2.2)

end BeamcProofs.EncodeVerify.Relocs
