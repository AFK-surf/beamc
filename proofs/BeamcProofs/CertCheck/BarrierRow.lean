import BeamcCore.CertCheck.Funs

/-!
# BIFCMP-ROW-TRUSTED (a): the checker reads the `B_BIFCMP` facts from BifCmp's runtime row

The cut checker treats a barrier as a target-only, non-collecting epoch boundary
(`certcheck_mach::barrier_is_boundary`: no source event, no collection, the frame kept, no value
moved) and decides whether a barrier collects (`barrier_collects`) and keeps the frame
(`barrier_keeps_frame`) from the barrier's runtime-entry row (`barrier_rt_row`): for `B_BIFCMP`
the row `NativeThunk::BifCmp` of `RT_ENTRIES`, whose checked mirror is
`MachEv.entryOf (.rt .BifCmp)` (`rt_entries_match_the_lean_table`), and for `B_ADD` / `B_SUB` the
rows `BifAdd` / `BifSub`. No other barrier has a row there. Every barrier but `B_BIFCMP` is paired
with a source event.

* `rt_row_bifCmp`: the extracted table's BifCmp row is `bifCmpRow` (`SpecSign`, no collection,
  no suspension, no exit, no heap write, empty footprint).
* `rt_row_bifAdd` / `rt_row_bifSub`: the arithmetic rows (`B_ADD`, `B_SUB`: paired, no collection).
* `barrier_is_boundary_eq` / `barrier_collects_eq` / `barrier_keeps_frame_eq`: what the three
  functions return, read off that row: a boundary exactly at `B_BIFCMP`, as before the change, so
  the walk lemmas keep their `B_BIFCMP` case split; now the case comes from the row, and a row that
  stopped being a boundary would turn `B_BIFCMP` into a paired barrier (fail-closed).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.BarrierRow

open BeamcCore.CertCheck

/-- BifCmp's row of `RT_ENTRIES` (R-RT-BifCmp, `table.rs`). -/
def bifCmpRow : BeamcCore.Verify.mach_verify.linear.table.RtEntry :=
  { key := BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp,
    kind := BeamcCore.Verify.mach_verify.linear.table.RtKind.SpecSign,
    footprint := 0#u8, collects := false, ctx_writes := 0#u16, suspends := false,
    may_exit := false, admitted := true, fetch_local := true, args := 0#u8, results := 0#u8,
    result := BeamcCore.Verify.mach_verify.linear.table.RtResult.Own, writes_heap := false,
    fail_sentinel := none, barrier := 0#u32 }

/-- A loop whose body keeps an invariant and decreases a measure returns, and its value satisfies
what every exit from an invariant state guarantees (as `RewriteSubst.loop_total_with`). -/
private theorem loop_total_with {State Output : Type}
    (body : State → Result (ControlFlow State Output)) (remaining : State → Nat)
    (invariant : State → Prop) (result : Output → Prop)
    (step : ∀ state, invariant state →
      (∃ out, body state = ok (.done out) ∧ result out) ∨
        (∃ next, body state = ok (.cont next) ∧ invariant next ∧ remaining next < remaining state)) :
    ∀ state, invariant state → ∃ out, loop body state = ok out ∧ result out := by
  intro state
  induction rank : remaining state using Nat.strong_induction_on generalizing state with
  | _ n ih =>
    intro valid
    rw [loop.eq_1]
    obtain ⟨out, finished, holds⟩ | ⟨next, continued, nextValid, decreases⟩ := step state valid
    · exact ⟨out, by simp only [finished, bind_ok], holds⟩
    · obtain ⟨out, run, holds⟩ := ih (remaining next) (rank ▸ decreases) next rfl nextValid
      exact ⟨out, by simp only [continued, bind_ok, run], holds⟩

private theorem next_usize (k : Usize) (room : k.val + 1 ≤ Usize.max) :
    ∃ next : Usize, k + 1#usize = ok next ∧ next.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#usize
  cases h : k + 1#usize <;> simp_all; scalar_tac

/-- What the checker reads of a non-collecting arithmetic row (`BifAdd`, `BifSub`): it answers a value (so it is no boundary), and
it neither collects nor suspends (so the frame is kept). -/
structure ArithRow (key : BeamcCore.Mach.abi_names.native_thunk.NativeThunk)
    (e : BeamcCore.Verify.mach_verify.linear.table.RtEntry) : Prop where
  key : e.key = key
  kind : e.kind = BeamcCore.Verify.mach_verify.linear.table.RtKind.SpecValue
  collects : e.collects = false
  suspends : e.suspends = false

/-- What the checker reads of the collecting arithmetic row (`BifMul`): it answers a value (so it is no boundary), and
it collects and suspends. -/
structure MulRow (e : BeamcCore.Verify.mach_verify.linear.table.RtEntry) : Prop where
  key : e.key = BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifMul
  kind : e.kind = BeamcCore.Verify.mach_verify.linear.table.RtKind.SpecValue
  collects : e.collects = true
  suspends : e.suspends = true

/-- What the checker reads of the `BsStartMatch` row: kind `RtBs` (no boundary, `barrier_keeps_frame` refuses it),
neither collects nor suspends. -/
structure BsStartRow (e : BeamcCore.Verify.mach_verify.linear.table.RtEntry) : Prop where
  key : e.key = BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BsStartMatch
  kind : e.kind = BeamcCore.Verify.mach_verify.linear.table.RtKind.RtBs
  collects : e.collects = false
  suspends : e.suspends = false

/-- What the checker reads of the `BsMatch` row: kind `RtBs` (no boundary, `barrier_keeps_frame` refuses it),
collects and does not suspend. -/
structure BsMatchRow (e : BeamcCore.Verify.mach_verify.linear.table.RtEntry) : Prop where
  key : e.key = BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BsMatch
  kind : e.kind = BeamcCore.Verify.mach_verify.linear.table.RtKind.RtBs
  collects : e.collects = true
  suspends : e.suspends = false

/-- The extracted `RT_ENTRIES`: twenty-one rows, the first fifteen of none of `BifCmp`, `BifAdd`, `BifSub`, `BsStartMatch`, `BsMatch`, `BifMul`, then theirs (rows 18–19 are `BsStartMatch`/`BsMatch`, row 20 is `BifMul`). -/
theorem rt_entries_bifCmp :
    ∃ a, mach_verify.linear.table.RT_ENTRIES = ok a ∧ a.val.length = 21 ∧
      (∀ j, j < 15 → ∃ e, a.val[j]? = some e ∧
        e.key ≠ BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp ∧
        e.key ≠ BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifAdd ∧
        e.key ≠ BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifSub ∧
        e.key ≠ BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BsStartMatch ∧
        e.key ≠ BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BsMatch ∧
        e.key ≠ BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifMul) ∧
      a.val[15]? = some bifCmpRow ∧
      (∃ e, a.val[16]? = some e ∧ ArithRow .BifAdd e) ∧
      (∃ e, a.val[17]? = some e ∧ ArithRow .BifSub e) ∧
      (∃ e, a.val[18]? = some e ∧ BsStartRow e) ∧
      (∃ e, a.val[19]? = some e ∧ BsMatchRow e) ∧
      (∃ e, a.val[20]? = some e ∧ MulRow e) := by
  have c1 : mach_verify.linear.table.CTX_EXC_CLASS = ok 64#u16 := by
    unfold mach_verify.linear.table.CTX_EXC_CLASS; rfl
  have c2 : mach_verify.linear.table.CTX_EXC_REASON = ok 128#u16 := by
    unfold mach_verify.linear.table.CTX_EXC_REASON; rfl
  have c3 : mach_verify.linear.table.CTX_EXC_TRACE = ok 256#u16 := by
    unfold mach_verify.linear.table.CTX_EXC_TRACE; rfl
  have s4 : (1#u16 <<< 4#i32 : Result Std.U16) = ok 16#u16 := rfl
  have s1 : (1#u16 <<< 1#i32 : Result Std.U16) = ok 2#u16 := rfl
  unfold mach_verify.linear.table.RT_ENTRIES
  simp only [mach_verify.linear.table.CTX_EXC, mach_verify.linear.table.CTX_STACK_LIMIT,
    mach_verify.linear.table.CTX_SAVED_SP, c1, c2, c3, s4, s1, lift, bind_ok]
  refine ⟨_, rfl, by simp [Array.make], ?_, by simp [Array.make, bifCmpRow],
    ⟨_, by simp only [Array.make]; rfl, rfl, rfl, rfl, rfl⟩,
    ⟨_, by simp only [Array.make]; rfl, rfl, rfl, rfl, rfl⟩,
    ⟨_, by simp only [Array.make]; rfl, rfl, rfl, rfl, rfl⟩,
    ⟨_, by simp only [Array.make]; rfl, rfl, rfl, rfl, rfl⟩,
    ⟨_, by simp only [Array.make]; rfl, rfl, rfl, rfl, rfl⟩⟩
  intro j hj
  have cs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> simp [Array.make]

/-- The derived `PartialEq` on `NativeThunk` against the six keys. -/
theorem nt_eq_ne {y : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    (hy : y = .BifCmp ∨ y = .BifAdd ∨ y = .BifSub ∨ y = .BsStartMatch ∨ y = .BsMatch ∨ y = .BifMul)
    (x : BeamcCore.Mach.abi_names.native_thunk.NativeThunk)
    (h : x ≠ y) :
    abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq x y = ok false := by
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> cases x <;> first
    | exact absurd rfl h
    | simp (config := { decide := true })
        [abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq, read_discriminant,
          BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]

theorem nt_eq_self (y : BeamcCore.Mach.abi_names.native_thunk.NativeThunk) :
    abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq y y = ok true := by
  simp [abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq]

/-- **`rt_row`'s scan** passes the rows of other keys and stops at the first row of the key. -/
theorem rt_row_scan {a} (hA : mach_verify.linear.table.RT_ENTRIES = ok a) (hlen : a.val.length = 21)
    {y : BeamcCore.Mach.abi_names.native_thunk.NativeThunk}
    (hy : y = .BifCmp ∨ y = .BifAdd ∨ y = .BifSub ∨ y = .BsStartMatch ∨ y = .BsMatch ∨ y = .BifMul)
    {n : Nat} (hn : n < 21) {r : BeamcCore.Verify.mach_verify.linear.table.RtEntry} (hr : a.val[n]? = some r)
    (hk : r.key = y) (hne : ∀ j, j < n → ∃ e, a.val[j]? = some e ∧ e.key ≠ y) :
    mach_verify.linear.table.rt_row y = ok (some r) := by
  -- one iteration at row `i < 21` holding `e`
  have body : ∀ (i : Usize) e, i.val < 21 → a.val[i.val]? = some e →
      mach_verify.linear.table.rt_row_loop.body y i =
      (do
        let b ← abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq e.key y
        if b then ok (ControlFlow.done (some e))
        else do
          let i2 ← i + 1#usize
          ok (ControlFlow.cont i2)) := by
    intro i e hi he
    have hlt : ¬ (i ≥ Slice.len (Array.to_slice a)) := by
      first
      | (simp only [Slice.len, Array.to_slice, ge_iff_le, not_le]; scalar_tac)
      | (intro hc
         have hv : (Slice.len (Array.to_slice a)).val ≤ i.val := hc
         simp [Slice.len, Array.to_slice, hlen] at hv
         omega)
    unfold mach_verify.linear.table.rt_row_loop.body mach_verify.linear.table.rt_entry_at
    simp only [hA, bind_ok, lift, if_neg hlt]
    simp [Array.index_usize, Array.getElem?_Usize_eq, he]
  unfold mach_verify.linear.table.rt_row mach_verify.linear.table.rt_row_loop
  obtain ⟨out, run, hout⟩ := loop_total_with
    (fun i1 => mach_verify.linear.table.rt_row_loop.body y i1)
    (fun i => 21 - i.val) (fun i => i.val ≤ n) (fun o => o = some r) (by
      intro i hi
      by_cases h : i.val = n
      · left
        refine ⟨some r, ?_, rfl⟩
        rw [body i r (by omega) (by rw [h]; exact hr), hk]
        simp only [nt_eq_self, bind_ok, ↓reduceIte]
      · right
        obtain ⟨e, he, hk⟩ := hne i.val (by omega)
        obtain ⟨m, hm, hmv⟩ := next_usize i (by scalar_tac)
        refine ⟨m, ?_, by omega, by omega⟩
        rw [body i e (by omega) he]
        simp only [nt_eq_ne hy _ hk, bind_ok, Bool.false_eq_true, ↓reduceIte, hm]) 0#usize
    (by simp)
  rw [run, hout]

/-- **The extracted table's BifCmp row** is `bifCmpRow`. -/
theorem rt_row_bifCmp :
    mach_verify.linear.table.rt_row BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp =
      ok (some bifCmpRow) := by
  obtain ⟨a, hA, hlen, hne, h15, -, -, -⟩ := rt_entries_bifCmp
  exact rt_row_scan hA hlen (.inl rfl) (by omega) h15 rfl fun j hj => by
    obtain ⟨e, he, h, -, -, -, -, -⟩ := hne j hj
    exact ⟨e, he, h⟩

/-- **The extracted table's `BifAdd` and `BifSub` rows.** -/
theorem rt_row_bifAdd : ∃ e, mach_verify.linear.table.rt_row .BifAdd = ok (some e) ∧ ArithRow .BifAdd e := by
  obtain ⟨a, hA, hlen, hne, h15, ⟨e16, h16, r16⟩, -, -⟩ := rt_entries_bifCmp
  refine ⟨e16, rt_row_scan hA hlen (.inr (.inl rfl)) (by omega) h16 r16.key fun j hj => ?_, r16⟩
  rcases Nat.lt_or_ge j 15 with h | h
  · obtain ⟨e, he, -, h, -, -, -, -⟩ := hne j h
    exact ⟨e, he, h⟩
  · obtain rfl : j = 15 := by omega
    exact ⟨_, h15, by simp [bifCmpRow]⟩

@[inherit_doc rt_row_bifAdd]
theorem rt_row_bifSub : ∃ e, mach_verify.linear.table.rt_row .BifSub = ok (some e) ∧ ArithRow .BifSub e := by
  obtain ⟨a, hA, hlen, hne, h15, ⟨e16, h16, r16⟩, ⟨e17, h17, r17⟩, -⟩ := rt_entries_bifCmp
  refine ⟨e17, rt_row_scan hA hlen (.inr (.inr (.inl rfl))) (by omega) h17 r17.key fun j hj => ?_, r17⟩
  rcases Nat.lt_or_ge j 15 with h | h
  · obtain ⟨e, he, -, -, h, -, -, -⟩ := hne j h
    exact ⟨e, he, h⟩
  · obtain rfl | rfl : j = 15 ∨ j = 16 := by omega
    · exact ⟨_, h15, by simp [bifCmpRow]⟩
    · exact ⟨_, h16, by rw [r16.key]; simp⟩

/-- **The extracted table's `BsStartMatch` and `BsMatch` rows.** -/
theorem rt_row_bsStartMatch :
    ∃ e, mach_verify.linear.table.rt_row .BsStartMatch = ok (some e) ∧ BsStartRow e := by
  obtain ⟨a, hA, hlen, hne, h15, ⟨e16, h16, r16⟩, ⟨e17, h17, r17⟩, ⟨e18, h18, r18⟩, -⟩ := rt_entries_bifCmp
  refine ⟨e18, rt_row_scan hA hlen (.inr (.inr (.inr (.inl rfl)))) (by omega) h18 r18.key fun j hj => ?_, r18⟩
  rcases Nat.lt_or_ge j 15 with h | h
  · obtain ⟨e, he, -, -, -, h, -, -⟩ := hne j h
    exact ⟨e, he, h⟩
  · obtain rfl | rfl | rfl : j = 15 ∨ j = 16 ∨ j = 17 := by omega
    · exact ⟨_, h15, by simp [bifCmpRow]⟩
    · exact ⟨_, h16, by rw [r16.key]; simp⟩
    · exact ⟨_, h17, by rw [r17.key]; simp⟩

@[inherit_doc rt_row_bsStartMatch]
theorem rt_row_bsMatch :
    ∃ e, mach_verify.linear.table.rt_row .BsMatch = ok (some e) ∧ BsMatchRow e := by
  obtain ⟨a, hA, hlen, hne, h15, ⟨e16, h16, r16⟩, ⟨e17, h17, r17⟩, ⟨e18, h18, r18⟩, ⟨e19, h19, r19⟩, -⟩ := rt_entries_bifCmp
  refine ⟨e19, rt_row_scan hA hlen (.inr (.inr (.inr (.inr (.inl rfl))))) (by omega) h19 r19.key fun j hj => ?_, r19⟩
  rcases Nat.lt_or_ge j 15 with h | h
  · obtain ⟨e, he, -, -, -, -, h, -⟩ := hne j h
    exact ⟨e, he, h⟩
  · obtain rfl | rfl | rfl | rfl : j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
    · exact ⟨_, h15, by simp [bifCmpRow]⟩
    · exact ⟨_, h16, by rw [r16.key]; simp⟩
    · exact ⟨_, h17, by rw [r17.key]; simp⟩
    · exact ⟨_, h18, by rw [r18.key]; simp⟩

/-- **The extracted table's `BifMul` row.** -/
theorem rt_row_bifMul : ∃ e, mach_verify.linear.table.rt_row .BifMul = ok (some e) ∧ MulRow e := by
  obtain ⟨a, hA, hlen, hne, h15, ⟨e16, h16, r16⟩, ⟨e17, h17, r17⟩, ⟨e18, h18, r18⟩, ⟨e19, h19, r19⟩, ⟨e20, h20, r20⟩⟩ := rt_entries_bifCmp
  refine ⟨e20, rt_row_scan hA hlen (.inr (.inr (.inr (.inr (.inr rfl))))) (by omega) h20 r20.key fun j hj => ?_, r20⟩
  rcases Nat.lt_or_ge j 15 with h | h
  · obtain ⟨e, he, -, -, -, -, -, h⟩ := hne j h
    exact ⟨e, he, h⟩
  · obtain rfl | rfl | rfl | rfl | rfl : j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 := by omega
    · exact ⟨_, h15, by simp [bifCmpRow]⟩
    · exact ⟨_, h16, by rw [r16.key]; simp⟩
    · exact ⟨_, h17, by rw [r17.key]; simp⟩
    · exact ⟨_, h18, by rw [r18.key]; simp⟩
    · exact ⟨_, h19, by rw [r19.key]; simp⟩

/-- The non-collecting paired barriers of term arithmetic: `B_ADD`, `B_SUB`. -/
def IsArith (op : Std.U32) : Prop := op = mach_verify.segprod.B_ADD ∨ op = mach_verify.segprod.B_SUB

instance (op : Std.U32) : Decidable (IsArith op) := by unfold IsArith; infer_instance

/-- The bit-syntax cursor barriers: `B_BS_START` (non-collecting) and `B_BS_MATCH` (collecting). -/
def IsBs (op : Std.U32) : Prop := op = mach_verify.segprod.B_BS_START ∨ op = mach_verify.segprod.B_BS_MATCH

instance (op : Std.U32) : Decidable (IsBs op) := by unfold IsBs; infer_instance

/-- `barrier_rt_row`: BifCmp's row at `B_BIFCMP`, a non-collecting arithmetic row at `B_ADD` and `B_SUB`,
the collecting `BifMul` row at `B_MUL`, the `RtBs` rows at `B_BS_START` (non-collecting) and `B_BS_MATCH` (collecting),
none elsewhere. -/
theorem barrier_rt_row_eq (op : Std.U32) :
    (op = mach_verify.segprod.B_BIFCMP ∧ certcheck_mach.barrier_rt_row op = ok (some bifCmpRow)) ∨
      (IsArith op ∧ op ≠ mach_verify.segprod.B_BIFCMP ∧
        ∃ k e, certcheck_mach.barrier_rt_row op = ok (some e) ∧ ArithRow k e) ∨
      (op = mach_verify.segprod.B_MUL ∧ op ≠ mach_verify.segprod.B_BIFCMP ∧ ¬ IsArith op ∧
        ∃ e, certcheck_mach.barrier_rt_row op = ok (some e) ∧ MulRow e) ∨
      (op = mach_verify.segprod.B_BS_START ∧ op ≠ mach_verify.segprod.B_BIFCMP ∧ ¬ IsArith op ∧ op ≠ mach_verify.segprod.B_MUL ∧
        ∃ e, certcheck_mach.barrier_rt_row op = ok (some e) ∧ BsStartRow e) ∨
      (op = mach_verify.segprod.B_BS_MATCH ∧ op ≠ mach_verify.segprod.B_BIFCMP ∧ ¬ IsArith op ∧ op ≠ mach_verify.segprod.B_MUL ∧
        ∃ e, certcheck_mach.barrier_rt_row op = ok (some e) ∧ BsMatchRow e) ∨
      (op ≠ mach_verify.segprod.B_BIFCMP ∧ ¬ IsArith op ∧ op ≠ mach_verify.segprod.B_MUL ∧ ¬ IsBs op ∧
        certcheck_mach.barrier_rt_row op = ok none) := by
  obtain ⟨ea, ha, ra⟩ := rt_row_bifAdd
  obtain ⟨es, hs, rs⟩ := rt_row_bifSub
  obtain ⟨em, hm, rm⟩ := rt_row_bifMul
  obtain ⟨ebs, hbs, rbs⟩ := rt_row_bsStartMatch
  obtain ⟨ebm, hbm, rbm⟩ := rt_row_bsMatch
  unfold certcheck_mach.barrier_rt_row
  by_cases h1 : op = mach_verify.segprod.B_BIFCMP
  · exact .inl ⟨h1, by rw [if_pos h1]; exact rt_row_bifCmp⟩
  by_cases h2 : op = mach_verify.segprod.B_ADD
  · exact .inr (.inl ⟨.inl h2, h1, _, ea, by rw [if_neg h1, if_pos h2]; exact ha, ra⟩)
  by_cases h3 : op = mach_verify.segprod.B_SUB
  · exact .inr (.inl ⟨.inr h3, h1, _, es, by rw [if_neg h1, if_neg h2, if_pos h3]; exact hs, rs⟩)
  by_cases h4 : op = mach_verify.segprod.B_MUL
  · exact .inr (.inr (.inl ⟨h4, h1, fun h => h.elim h2 h3, em, by rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; exact hm, rm⟩))
  by_cases h5 : op = mach_verify.segprod.B_BS_START
  · exact .inr (.inr (.inr (.inl ⟨h5, h1, fun h => h.elim h2 h3, h4, ebs,
      by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]; exact hbs, rbs⟩)))
  by_cases h6 : op = mach_verify.segprod.B_BS_MATCH
  · exact .inr (.inr (.inr (.inr (.inl ⟨h6, h1, fun h => h.elim h2 h3, h4, ebm,
      by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]; exact hbm, rbm⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨h1, fun h => h.elim h2 h3, h4, fun h => h.elim h5 h6,
      by rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]⟩))))

/-- An arithmetic row is no boundary: it answers a value. -/
theorem row_is_boundary_arith {k e} (h : ArithRow k e) : certcheck_mach.row_is_boundary e = ok false := by
  obtain ⟨-, hk, -, -⟩ := h
  unfold certcheck_mach.row_is_boundary
  first
  | simp (config := { decide := true }) [hk, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant,
      BeamcCore.Verify.mach_verify.linear.table.RtKind.read_discriminant]
  | simp (config := { decide := true }) [hk, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant]

/-- `BifMul`'s row is no boundary: it answers a value. -/
theorem row_is_boundary_mul {e} (h : MulRow e) : certcheck_mach.row_is_boundary e = ok false := by
  obtain ⟨-, hk, -, -⟩ := h
  unfold certcheck_mach.row_is_boundary
  first
  | simp (config := { decide := true }) [hk, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant,
      BeamcCore.Verify.mach_verify.linear.table.RtKind.read_discriminant]
  | simp (config := { decide := true }) [hk, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant]

/-- `bifCmpRow` is a boundary row (BIFCMP-ROW-TRUSTED 1-3 read from it). -/
theorem row_is_boundary_bifCmp : certcheck_mach.row_is_boundary bifCmpRow = ok true := by
  unfold certcheck_mach.row_is_boundary
  first
  | simp (config := { decide := true }) [bifCmpRow, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant,
      BeamcCore.Verify.mach_verify.linear.table.RtKind.read_discriminant]
  | simp (config := { decide := true }) [bifCmpRow, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant]

/-- A bit-syntax cursor row is no boundary: its kind is `RtBs`. -/
theorem row_is_boundary_rtBs {e} (hk : e.kind = BeamcCore.Verify.mach_verify.linear.table.RtKind.RtBs) :
    certcheck_mach.row_is_boundary e = ok false := by
  unfold certcheck_mach.row_is_boundary
  first
  | simp (config := { decide := true }) [hk, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant,
      BeamcCore.Verify.mach_verify.linear.table.RtKind.read_discriminant]
  | simp (config := { decide := true }) [hk, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant]

/-- **`barrier_is_boundary`** holds exactly at `B_BIFCMP`, read from BifCmp's row. -/
theorem barrier_is_boundary_eq (op : Std.U32) :
    certcheck_mach.barrier_is_boundary op = ok (decide (op = mach_verify.segprod.B_BIFCMP)) := by
  unfold certcheck_mach.barrier_is_boundary
  rcases barrier_rt_row_eq op with
    ⟨h, e⟩ | ⟨-, h, _, _, e, r⟩ | ⟨-, h, -, _, e, r⟩ | ⟨-, h, -, -, _, e, r⟩ | ⟨-, h, -, -, _, e, r⟩ |
    ⟨h, -, -, -, e⟩ <;> rw [e]
  · simp [h, row_is_boundary_bifCmp]
  · simp [h, row_is_boundary_arith r]
  · simp [h, row_is_boundary_mul r]
  · simp [h, row_is_boundary_rtBs r.kind]
  · simp [h, row_is_boundary_rtBs r.kind]
  · simp [h]

/-- **`barrier_collects`**: every barrier but `B_BIFCMP`, `B_ADD`, `B_SUB` and `B_BS_START`, whose rows do not collect. -/
theorem barrier_collects_eq (op : Std.U32) :
    certcheck_mach.barrier_collects op = ok (decide (op ≠ mach_verify.segprod.B_BIFCMP ∧ ¬ IsArith op ∧ op ≠ mach_verify.segprod.B_BS_START)) := by
  unfold certcheck_mach.barrier_collects
  rcases barrier_rt_row_eq op with
    ⟨h, e⟩ | ⟨ha, h, _, _, e, r⟩ | ⟨hm, -, ha, _, e, r⟩ | ⟨hbs, h, ha, -, _, e, r⟩ | ⟨hbm, h, ha, -, _, e, r⟩ |
    ⟨h, ha, -, hb, e⟩ <;> rw [e]
  · simp [h, bifCmpRow]
  · simp [ha, r.collects]
  · simp (config := { decide := true }) [hm, ha, r.collects, IsArith,
      mach_verify.segprod.B_MUL, mach_verify.segprod.B_BIFCMP,
      mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB, mach_verify.segprod.B_BS_START]
  · simp [hbs, r.collects]
  · simp (config := { decide := true }) [hbm, r.collects, IsArith,
      mach_verify.segprod.B_BIFCMP, mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB,
      mach_verify.segprod.B_BS_MATCH, mach_verify.segprod.B_BS_START]
  · simp [h, ha, show op ≠ mach_verify.segprod.B_BS_START from fun hx => hb (.inl hx)]

/-- A compiled call collects. -/
theorem collects_direct : certcheck_mach.barrier_collects mach_verify.segprod.B_CALL_DIRECT = ok true := by
  rw [barrier_collects_eq]
  simp (config := { decide := true }) [IsArith, mach_verify.segprod.B_CALL_DIRECT, mach_verify.segprod.B_BIFCMP,
    mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB, mach_verify.segprod.B_BS_START]

/-- A `call_bif_direct` collects. -/
theorem collects_bif : certcheck_mach.barrier_collects mach_verify.segprod.B_CALL_BIF = ok true := by
  rw [barrier_collects_eq]
  simp (config := { decide := true }) [IsArith, mach_verify.segprod.B_CALL_BIF, mach_verify.segprod.B_BIFCMP,
    mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB, mach_verify.segprod.B_BS_START]

/-- A `MakeFun` collects. -/
theorem collects_makeFun : certcheck_mach.barrier_collects mach_verify.linear.table.BAR_MAKE_FUN = ok true := by
  rw [barrier_collects_eq]
  simp (config := { decide := true }) [IsArith, mach_verify.linear.table.BAR_MAKE_FUN, mach_verify.segprod.B_BIFCMP,
    mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB, mach_verify.segprod.B_BS_START]

/-- A `send` collects. -/
theorem collects_send : certcheck_mach.barrier_collects mach_verify.segprod.B_SEND = ok true := by
  rw [barrier_collects_eq]
  simp (config := { decide := true }) [IsArith, mach_verify.segprod.B_SEND, mach_verify.segprod.B_BIFCMP,
    mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB, mach_verify.segprod.B_BS_START]

/-- A `mul` collects. -/
theorem collects_mul : certcheck_mach.barrier_collects mach_verify.segprod.B_MUL = ok true := by
  rw [barrier_collects_eq]
  simp (config := { decide := true }) [IsArith, mach_verify.segprod.B_MUL, mach_verify.segprod.B_BIFCMP,
    mach_verify.segprod.B_ADD, mach_verify.segprod.B_SUB, mach_verify.segprod.B_BS_START]

/-- **`barrier_keeps_frame`** holds exactly at the three barriers whose rows do not collect and are not `RtBs`. -/
theorem barrier_keeps_frame_eq (op : Std.U32) :
    certcheck_mach.barrier_keeps_frame op =
      ok (decide (op = mach_verify.segprod.B_BIFCMP ∨ IsArith op)) := by
  unfold certcheck_mach.barrier_keeps_frame
  rcases barrier_rt_row_eq op with
    ⟨h, e⟩ | ⟨ha, h, _, _, e, r⟩ | ⟨-, h, ha, _, e, r⟩ | ⟨hb, h, ha, -, _, e, r⟩ | ⟨hb, h, ha, -, _, e, r⟩ |
    ⟨h, ha, -, -, e⟩ <;> rw [e]
  · simp (config := { decide := true }) [h, bifCmpRow,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant,
      BeamcCore.Verify.mach_verify.linear.table.RtKind.read_discriminant]
  · simp (config := { decide := true }) [ha, r.collects, r.suspends, r.kind,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant,
      BeamcCore.Verify.mach_verify.linear.table.RtKind.read_discriminant]
  · simp [h, ha, r.collects]
  · simp (config := { decide := true }) [h, ha, r.collects, r.suspends, r.kind,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      mach_verify.linear.table.RtKind.Insts.CoreCmpPartialEqRtKind.eq, read_discriminant,
      BeamcCore.Verify.mach_verify.linear.table.RtKind.read_discriminant]
  · simp [h, ha, r.collects]
  · simp [h, ha]

end BeamcProofs.CertCheck.BarrierRow
