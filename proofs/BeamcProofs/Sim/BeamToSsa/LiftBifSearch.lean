import BeamcProofs.Sim.BeamToSsa.LiftAtomOrderEvaluation
import BeamcProofs.ScalarEval

/-!
# `is_otp_bif` is a binary search over `BIF_ROWS` (one lemma for every name)

`bifSearch` is the search as a pure function of the extracted table `ssa.bifs.BIF_ROWS`, step for
step the loop of `ssa::bifs::is_otp_bif` (`isOtpBifLoop_eq`): the comparison of a row is
`cmp_bytes` on the module and the function bytes, then the arity (`compareBifRow_eq`). So a name
resolves BIF first as soon as the kernel evaluates `bifSearch` on it to `true`
(`resolves_of_search`, closed by `decide +kernel`); no per-name file, no generated row lemmas.
-/

namespace BeamcProofs.Sim.BeamToSsa.LiftBifSearch

open Aeneas Aeneas.Std Result BeamcCore.Lift
open BeamcProofs.Ssa (spec_iff_ok)
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture.AtomOrdering (comparePrefix)

/-- `cmp_bytes` as a function of the two byte lists. -/
def cmpBytes (a b : List U8) : I32 :=
  let res := comparePrefix (min a.length b.length) a b
  if res != 0#i32 then res else
    if a.length < b.length then (-1)#i32 else
    if b.length < a.length then 1#i32 else 0#i32

theorem cmpBytes_eq (a b : Slice U8) : ssa.atoms.cmp_bytes a b = ok (cmpBytes a.val b.val) := by
  rw [LiftOptimizedEcho.Fixture.AtomOrdering.AtomComparison.compareBytes]
  simp only [cmpBytes]
  split <;> (try split) <;> (try split) <;> simp_all

/-- One row against the key: `compare_bif_row`. -/
def rowCmp (e : ssa.bifs.BifEntry) (m f : Str) (a : U32) : I32 :=
  let o := cmpBytes e.module.val m.val
  if o != 0#i32 then o else
    let o1 := cmpBytes e.function.val f.val
    if o1 != 0#i32 then o1 else
      if UScalar.cast .U32 e.arity < a then (-1)#i32 else
      if UScalar.cast .U32 e.arity > a then 1#i32 else 0#i32

/-- `Str` is a plain `def` over `Slice U8`, so `bind_tc_ok` does not match `ok (s : Str)` up to
reducible unfolding; this states the `as_bytes` bind on `Str` itself. -/
theorem as_bytes_bind {β : Type} (s : Str) (g : Slice U8 → Result β) :
    (do let x ← core.str.Str.as_bytes s; g x) = g s := by
  unfold core.str.Str.as_bytes
  exact bind_tc_ok (α := Slice U8) s g

theorem cmpBytes_str (x y : Str) : ssa.atoms.cmp_bytes x y = ok (cmpBytes x.val y.val) :=
  cmpBytes_eq x y

theorem compareBifRow_eq (e : ssa.bifs.BifEntry) (m f : Str) (a : U32) :
    ssa.bifs.compare_bif_row e m f a = ok (rowCmp e m f a) := by
  unfold ssa.bifs.compare_bif_row
  simp only [as_bytes_bind, cmpBytes_str, lift, rowCmp]
  split_ifs <;> first | rfl | (simp_all <;> split_ifs <;> first | rfl | omega)

/-- The search, `fuel` halvings deep, over rows `[lo, hi)` of `BIF_ROWS`. -/
def bifSearch : Nat → Nat → Nat → Str → Str → U32 → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, lo, hi, m, f, a =>
    if hi ≤ lo then false else
      let mid := lo + (hi - lo) / 2
      match ssa.bifs.BIF_ROWS.val[mid]? with
      | none => false
      | some e =>
        let c := rowCmp e m f a
        if c < 0#i32 then bifSearch fuel (mid + 1) hi m f a
        else if c > 0#i32 then bifSearch fuel lo mid m f a
        else true

theorem bifRows_length : ssa.bifs.BIF_ROWS.val.length = 559 := by
  simpa using ssa.bifs.BIF_ROWS.property

theorem bifCount_val : ssa.bifs.BIF_COUNT.val = 559 := by
  unfold ssa.bifs.BIF_COUNT; rfl

/-- **The extracted loop is `bifSearch`** on every range of the table it can be called with. -/
theorem isOtpBifLoop_eq (m f : Str) (a : U32) :
    ∀ (fuel : Nat) (lo hi : Usize), hi.val ≤ 559 → lo.val ≤ hi.val → hi.val - lo.val < 2 ^ fuel →
      ssa.bifs.is_otp_bif_loop m f a lo hi = ok (bifSearch fuel lo.val hi.val m f a) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi _ hle hlt
    have e : hi.val = lo.val := by simp at hlt; omega
    unfold ssa.bifs.is_otp_bif_loop
    rw [loop.eq_1]
    have ge : lo ≥ hi := by show hi.val ≤ lo.val; omega
    simp [ssa.bifs.is_otp_bif_loop.body, ge, bifSearch]
  | succ fuel ih =>
    intro lo hi hhi hle hlt
    unfold ssa.bifs.is_otp_bif_loop
    rw [loop.eq_1]
    by_cases ge : lo ≥ hi
    · have ge' : hi.val ≤ lo.val := ge
      simp [ssa.bifs.is_otp_bif_loop.body, ge, bifSearch, ge']
    · have lt : lo.val < hi.val := by
        have : ¬ hi.val ≤ lo.val := ge
        omega
      obtain ⟨i, hi', iv⟩ := (spec_iff_ok _ _).mp (UScalar.sub_spec (x := hi) (y := lo) hle)
      obtain ⟨i1, hi1, i1v⟩ := UScalar.div_spec i (y := 2#usize) (by simp)
      have i1v' : i1.val = (hi.val - lo.val) / 2 := by rw [i1v, iv.1]; simp
      obtain ⟨mid, hmid, midv⟩ := (spec_iff_ok _ _).mp
        (UScalar.add_spec (x := lo) (y := i1) (by rw [i1v']; scalar_tac))
      have midv' : mid.val = lo.val + (hi.val - lo.val) / 2 := by rw [midv, i1v']
      have midLt : mid.val < 559 := by omega
      have rowsLen := bifRows_length
      have hrow : ssa.bifs.BIF_ROWS.val[mid.val]? = some ssa.bifs.BIF_ROWS.val[mid.val] :=
        List.getElem?_eq_getElem (by omega)
      have hidx : ssa.bifs.BIF_ROWS.index_usize mid = ok ssa.bifs.BIF_ROWS.val[mid.val] := by
        simp [Array.index_usize, Array.getElem?_Usize_eq, hrow]
      have hcmp : ssa.bifs.compare_bif mid m f a = ok (rowCmp ssa.bifs.BIF_ROWS.val[mid.val] m f a) := by
        unfold ssa.bifs.compare_bif
        rw [hidx, bind_ok, compareBifRow_eq]
      have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      simp only [ssa.bifs.is_otp_bif_loop.body, ge, ite_false, hi', hi1, hmid, hcmp, bind_ok]
      simp only [bifSearch, ← midv', hrow]
      have nle : ¬ hi.val ≤ lo.val := by omega
      simp only [nle, ite_false]
      by_cases cl : rowCmp ssa.bifs.BIF_ROWS.val[mid.val] m f a < 0#i32
      · obtain ⟨lo1, hlo1, lo1v⟩ := (spec_iff_ok _ _).mp
          (UScalar.add_spec (x := mid) (y := 1#usize) (by scalar_tac))
        have lo1v' : lo1.val = mid.val + 1 := by simpa using lo1v
        simp only [cl, ite_true, hlo1, bind_ok]
        rw [← lo1v']
        exact ih lo1 hi hhi (by omega) (by omega)
      · by_cases cg : rowCmp ssa.bifs.BIF_ROWS.val[mid.val] m f a > 0#i32
        · simp only [cl, cg, ite_false, ite_true, bind_ok]
          exact ih lo mid (by omega) (by omega) (by omega)
        · simp only [cl, cg, ite_false, bind_ok]

/-- The same search over `DIRECT_FAST_BIFS` (`is_direct_fast_bif`). -/
def directSearch : Nat → Nat → Nat → Str → Str → U32 → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, lo, hi, m, f, a =>
    if hi ≤ lo then false else
      let mid := lo + (hi - lo) / 2
      match ssa.bifs.DIRECT_FAST_BIFS.val[mid]? with
      | none => false
      | some e =>
        let c := rowCmp e m f a
        if c < 0#i32 then directSearch fuel (mid + 1) hi m f a
        else if c > 0#i32 then directSearch fuel lo mid m f a
        else true

theorem directRows_length : ssa.bifs.DIRECT_FAST_BIFS.val.length = 14 := by
  simpa using ssa.bifs.DIRECT_FAST_BIFS.property

theorem directCount_val : ssa.bifs.DIRECT_FAST_BIF_COUNT.val = 14 := by
  unfold ssa.bifs.DIRECT_FAST_BIF_COUNT; rfl

/-- **The extracted loop is `directSearch`.** -/
theorem isDirectLoop_eq (m f : Str) (a : U32) :
    ∀ (fuel : Nat) (lo hi : Usize), hi.val ≤ 14 → lo.val ≤ hi.val → hi.val - lo.val < 2 ^ fuel →
      ssa.bifs.is_direct_fast_bif_loop m f a lo hi = ok (directSearch fuel lo.val hi.val m f a) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi _ hle hlt
    have e : hi.val = lo.val := by simp at hlt; omega
    unfold ssa.bifs.is_direct_fast_bif_loop
    rw [loop.eq_1]
    have ge : lo ≥ hi := by show hi.val ≤ lo.val; omega
    simp [ssa.bifs.is_direct_fast_bif_loop.body, ge, directSearch]
  | succ fuel ih =>
    intro lo hi hhi hle hlt
    unfold ssa.bifs.is_direct_fast_bif_loop
    rw [loop.eq_1]
    by_cases ge : lo ≥ hi
    · have ge' : hi.val ≤ lo.val := ge
      simp [ssa.bifs.is_direct_fast_bif_loop.body, ge, directSearch, ge']
    · have lt : lo.val < hi.val := by
        have : ¬ hi.val ≤ lo.val := ge
        omega
      obtain ⟨i, hi', iv⟩ := (spec_iff_ok _ _).mp (UScalar.sub_spec (x := hi) (y := lo) hle)
      obtain ⟨i1, hi1, i1v⟩ := UScalar.div_spec i (y := 2#usize) (by simp)
      have i1v' : i1.val = (hi.val - lo.val) / 2 := by rw [i1v, iv.1]; simp
      obtain ⟨mid, hmid, midv⟩ := (spec_iff_ok _ _).mp
        (UScalar.add_spec (x := lo) (y := i1) (by rw [i1v']; scalar_tac))
      have midv' : mid.val = lo.val + (hi.val - lo.val) / 2 := by rw [midv, i1v']
      have midLt : mid.val < 14 := by omega
      have rowsLen := directRows_length
      have hrow : ssa.bifs.DIRECT_FAST_BIFS.val[mid.val]? = some ssa.bifs.DIRECT_FAST_BIFS.val[mid.val] :=
        List.getElem?_eq_getElem (by omega)
      have hidx : ssa.bifs.DIRECT_FAST_BIFS.index_usize mid = ok ssa.bifs.DIRECT_FAST_BIFS.val[mid.val] := by
        simp [Array.index_usize, Array.getElem?_Usize_eq, hrow]
      have hcmp : ssa.bifs.compare_direct_fast_bif mid m f a = ok (rowCmp ssa.bifs.DIRECT_FAST_BIFS.val[mid.val] m f a) := by
        unfold ssa.bifs.compare_direct_fast_bif
        rw [hidx, bind_ok, compareBifRow_eq]
      have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
      simp only [ssa.bifs.is_direct_fast_bif_loop.body, ge, ite_false, hi', hi1, hmid, hcmp, bind_ok]
      simp only [directSearch, ← midv', hrow]
      have nle : ¬ hi.val ≤ lo.val := by omega
      simp only [nle, ite_false]
      by_cases cl : rowCmp ssa.bifs.DIRECT_FAST_BIFS.val[mid.val] m f a < 0#i32
      · obtain ⟨lo1, hlo1, lo1v⟩ := (spec_iff_ok _ _).mp
          (UScalar.add_spec (x := mid) (y := 1#usize) (by scalar_tac))
        have lo1v' : lo1.val = mid.val + 1 := by simpa using lo1v
        simp only [cl, ite_true, hlo1, bind_ok]
        rw [← lo1v']
        exact ih lo1 hi hhi (by omega) (by omega)
      · by_cases cg : rowCmp ssa.bifs.DIRECT_FAST_BIFS.val[mid.val] m f a > 0#i32
        · simp only [cl, cg, ite_false, ite_true, bind_ok]
          exact ih lo mid (by omega) (by omega) (by omega)
        · simp only [cl, cg, ite_false, bind_ok]

/-- **A name neither search finds does not resolve BIF first.** -/
theorem resolves_false_of_search {m f : Str} {a : U32} (h1 : bifSearch 10 0 559 m f a = false)
    (h2 : directSearch 4 0 14 m f a = false) : ssa.bifs.resolves_to_bif m f a = ok false := by
  have e1 := isOtpBifLoop_eq m f a 10 0#usize ssa.bifs.BIF_COUNT
    (by rw [bifCount_val]) (by simp) (by rw [bifCount_val]; decide)
  have e2 := isDirectLoop_eq m f a 4 0#usize ssa.bifs.DIRECT_FAST_BIF_COUNT
    (by rw [directCount_val]) (by simp) (by rw [directCount_val]; decide)
  rw [bifCount_val] at e1
  rw [directCount_val] at e2
  unfold ssa.bifs.resolves_to_bif ssa.bifs.is_otp_bif ssa.bifs.is_direct_fast_bif
  simp only [show (0#usize : Usize).val = 0 from rfl] at h1 h2 e1 e2
  rw [e1, bind_ok, h1, e2, h2]
  rfl

/-- `resolves_to_bif` answers on every name (the two table searches). -/
theorem resolves_total (m f : Str) (a : U32) : ∃ b, ssa.bifs.resolves_to_bif m f a = ok b := by
  have e1 := isOtpBifLoop_eq m f a 10 0#usize ssa.bifs.BIF_COUNT
    (by rw [bifCount_val]) (by simp) (by rw [bifCount_val]; decide)
  have e2 := isDirectLoop_eq m f a 4 0#usize ssa.bifs.DIRECT_FAST_BIF_COUNT
    (by rw [directCount_val]) (by simp) (by rw [directCount_val]; decide)
  rw [bifCount_val] at e1
  rw [directCount_val] at e2
  unfold ssa.bifs.resolves_to_bif ssa.bifs.is_otp_bif ssa.bifs.is_direct_fast_bif
  rw [e1, bind_ok]
  split
  · exact ⟨_, rfl⟩
  · rw [e2]; exact ⟨_, rfl⟩

/-- **A name `bifSearch` finds resolves BIF first.** -/
theorem resolves_of_search {m f : Str} {a : U32} (h : bifSearch 10 0 559 m f a = true) :
    ssa.bifs.resolves_to_bif m f a = ok true := by
  have e := isOtpBifLoop_eq m f a 10 0#usize ssa.bifs.BIF_COUNT
    (by rw [bifCount_val]) (by simp) (by rw [bifCount_val]; decide)
  rw [bifCount_val] at e
  unfold ssa.bifs.resolves_to_bif ssa.bifs.is_otp_bif
  rw [e, bind_ok]
  simp only [show (0#usize : Usize).val = 0 from rfl] at h ⊢
  rw [h]
  rfl

/-- A list no longer than `U32.max` fits a `Usize`. `Usize.max` depends on the platform word size,
so the kernel cannot decide `l.length ≤ Usize.max` directly; callers decide the `Nat` bound. -/
theorem len_ok {α} (l : List α) (h : l.length ≤ 4294967295) : l.length ≤ Usize.max := by
  have := BeamcProofs.usize_max_ge; rw [UScalar.max_USize_eq] at this
  omega

/-- A `String` literal's `deref` is its UTF-8 bytes. -/
theorem deref_ok (s : String) (h : (beamc_core.utf8Bytes s).length ≤ 4294967295) :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s =
      ok (Slice.from (beamc_core.utf8Bytes s) (len_ok _ h)) := by
  unfold alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
  exact dite_eq_left (len_ok _ h)

/-- **A builtin name the search finds**, in the shape `admitted_resolves` states: its `deref`, its
arity as a `U32`, and BIF-first resolution. -/
theorem found (m : Str) (f : String) (n : Nat) (hd : (beamc_core.utf8Bytes f).length ≤ 4294967295)
    (hn : n < 2 ^ 32)
    (hs : bifSearch 10 0 559 m (Slice.from (beamc_core.utf8Bytes f) (len_ok _ hd))
      ⟨BitVec.ofNat 32 n⟩ = true) :
    ∃ (ds : Str) (ua : U32), alloc.string.String.Insts.CoreOpsDerefDerefStr.deref f = ok ds ∧
      ua.val = n ∧ ssa.bifs.resolves_to_bif m ds ua = ok true :=
  ⟨_, ⟨BitVec.ofNat 32 n⟩, deref_ok f hd, by simp [UScalar.val]; omega, resolves_of_search hs⟩

/-- **A builtin row the search accepts, any module** (R2c): both names are non-empty and fit a
`U32` length, the row is not `erlang:apply/2,3`, its arity fits a `U32`, and `bifSearch` finds it.
A `Bool`, so a whole table is checked by one kernel evaluation of `List.all`. -/
def rowFound (t : String × String × Nat) : Bool :=
  if hm : (beamc_core.utf8Bytes t.1).length ≤ 4294967295 then
    if hf : (beamc_core.utf8Bytes t.2.1).length ≤ 4294967295 then
      !t.1.isEmpty && !t.2.1.isEmpty && !(t.1 == "erlang" && t.2.1 == "apply") &&
        decide (t.2.2 < 2 ^ 32) &&
        bifSearch 10 0 559 (Slice.from (beamc_core.utf8Bytes t.1) (len_ok _ hm))
          (Slice.from (beamc_core.utf8Bytes t.2.1) (len_ok _ hf)) ⟨BitVec.ofNat 32 t.2.2⟩
    else false
  else false

/-- What `rowFound` gives: the shape `admitted_resolves` states, for any module. -/
theorem rowFound_spec {t : String × String × Nat} (h : rowFound t = true) :
    t.1 ≠ "" ∧ t.2.1 ≠ "" ∧ ¬ (t.1 = "erlang" ∧ t.2.1 = "apply") ∧
    ∃ (dm ds : Str) (ua : U32), alloc.string.String.Insts.CoreOpsDerefDerefStr.deref t.1 = ok dm ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref t.2.1 = ok ds ∧
      ua.val = t.2.2 ∧ ssa.bifs.resolves_to_bif dm ds ua = ok true := by
  unfold rowFound at h
  split at h
  · rename_i hm
    split at h
    · rename_i hf
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      have hn : t.2.2 < 2 ^ 32 := of_decide_eq_true h4
      refine ⟨?_, ?_, ?_, _, _, ⟨BitVec.ofNat 32 t.2.2⟩, deref_ok t.1 hm, deref_ok t.2.1 hf,
        ?_, resolves_of_search h5⟩
      · intro e; rw [e] at h1; exact absurd h1 (by decide)
      · intro e; rw [e] at h2; exact absurd h2 (by decide)
      · rintro ⟨e1, e2⟩; rw [e1, e2] at h3; exact absurd h3 (by decide)
      · simp [UScalar.val]; omega
    · exact absurd h (by decide)
  · exact absurd h (by decide)

end BeamcProofs.Sim.BeamToSsa.LiftBifSearch
