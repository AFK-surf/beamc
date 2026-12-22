import BeamcCore.CertCheck.Funs

/-!
# BIFCMP-ROW-TRUSTED (a): the checker reads the `B_BIFCMP` facts from BifCmp's runtime row

The cut checker treats a barrier as a target-only, non-collecting epoch boundary
(`certcheck_mach::barrier_is_boundary`: no source event, no collection, the frame kept, no value
moved) and decides whether a barrier collects (`barrier_collects`) and keeps the frame
(`barrier_keeps_frame`) from the barrier's runtime-entry row (`barrier_rt_row`): for `B_BIFCMP`
the row `NativeThunk::BifCmp` of `RT_ENTRIES`, whose checked mirror is
`MachEv.entryOf (.rt .BifCmp)` (`rt_entries_match_the_lean_table`). Every other barrier has no row
there and is paired with a source event.

* `rt_row_bifCmp`: the extracted table's BifCmp row is `bifCmpRow` (`SpecSign`, no collection,
  no suspension, no exit, no heap write, empty footprint).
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
    may_exit := false, admitted := false, fetch_local := true, args := 0#u8, results := 0#u8,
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

/-- The extracted `RT_ENTRIES`: sixteen rows, the first fifteen not BifCmp's, the last `bifCmpRow`. -/
theorem rt_entries_bifCmp :
    ∃ a, mach_verify.linear.table.RT_ENTRIES = ok a ∧ a.val.length = 16 ∧
      (∀ j, j < 15 → ∃ e, a.val[j]? = some e ∧
        e.key ≠ BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp) ∧
      a.val[15]? = some bifCmpRow := by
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
  refine ⟨_, rfl, by simp [Array.make], ?_, by simp [Array.make, bifCmpRow]⟩
  intro j hj
  have cs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
      j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> simp [Array.make]

/-- The derived `PartialEq` on `NativeThunk` against `BifCmp`. -/
theorem nt_eq_bifCmp_ne (x : BeamcCore.Mach.abi_names.native_thunk.NativeThunk)
    (h : x ≠ BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp) :
    abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq x
      BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp = ok false := by
  cases x <;> first
    | exact absurd rfl h
    | simp (config := { decide := true })
        [abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq, read_discriminant,
          BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]

theorem nt_eq_bifCmp_self :
    abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq
      BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp
      BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp = ok true := by
  simp [abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq]

/-- **The extracted table's BifCmp row** is `bifCmpRow`: `rt_row`'s scan passes the fifteen rows
before it (other keys) and stops at it. -/
theorem rt_row_bifCmp :
    mach_verify.linear.table.rt_row BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp =
      ok (some bifCmpRow) := by
  obtain ⟨a, hA, hlen, hne, h15⟩ := rt_entries_bifCmp
  -- one iteration at row `i < 16` holding `e`
  have body : ∀ (i : Usize) e, i.val < 16 → a.val[i.val]? = some e →
      mach_verify.linear.table.rt_row_loop.body
        BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp i =
      (do
        let b ← abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq e.key
          BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp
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
    (fun i1 => mach_verify.linear.table.rt_row_loop.body
      BeamcCore.Mach.abi_names.native_thunk.NativeThunk.BifCmp i1)
    (fun i => 16 - i.val) (fun i => i.val ≤ 15) (fun r => r = some bifCmpRow) (by
      intro i hi
      by_cases h : i.val = 15
      · left
        refine ⟨some bifCmpRow, ?_, rfl⟩
        rw [body i bifCmpRow (by omega) (by rw [h]; exact h15)]
        simp only [bifCmpRow, nt_eq_bifCmp_self, bind_ok, ↓reduceIte]
      · right
        obtain ⟨e, he, hk⟩ := hne i.val (by omega)
        obtain ⟨n, hn, hnv⟩ := next_usize i (by scalar_tac)
        refine ⟨n, ?_, by omega, by omega⟩
        rw [body i e (by omega) he]
        simp only [nt_eq_bifCmp_ne _ hk, bind_ok, Bool.false_eq_true, ↓reduceIte, hn]) 0#usize
    (by simp)
  rw [run, hout]

/-- `barrier_rt_row`: BifCmp's row at `B_BIFCMP`, none elsewhere. -/
theorem barrier_rt_row_eq (op : Std.U32) :
    certcheck_mach.barrier_rt_row op =
      ok (if op = mach_verify.segprod.B_BIFCMP then some bifCmpRow else none) := by
  unfold certcheck_mach.barrier_rt_row
  split <;> simp_all [rt_row_bifCmp]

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

/-- **`barrier_is_boundary`** holds exactly at `B_BIFCMP`, read from BifCmp's row. -/
theorem barrier_is_boundary_eq (op : Std.U32) :
    certcheck_mach.barrier_is_boundary op = ok (decide (op = mach_verify.segprod.B_BIFCMP)) := by
  unfold certcheck_mach.barrier_is_boundary
  rw [barrier_rt_row_eq]
  by_cases h : op = mach_verify.segprod.B_BIFCMP <;> simp [h, row_is_boundary_bifCmp]

/-- **`barrier_collects`**: every barrier but `B_BIFCMP`, whose row does not collect. -/
theorem barrier_collects_eq (op : Std.U32) :
    certcheck_mach.barrier_collects op = ok (decide (op ≠ mach_verify.segprod.B_BIFCMP)) := by
  unfold certcheck_mach.barrier_collects
  rw [barrier_rt_row_eq]
  by_cases h : op = mach_verify.segprod.B_BIFCMP <;> simp [h, bifCmpRow]

/-- **`barrier_keeps_frame`** holds exactly at `B_BIFCMP`. -/
theorem barrier_keeps_frame_eq (op : Std.U32) :
    certcheck_mach.barrier_keeps_frame op = ok (decide (op = mach_verify.segprod.B_BIFCMP)) := by
  unfold certcheck_mach.barrier_keeps_frame
  exact barrier_is_boundary_eq op

end BeamcProofs.CertCheck.BarrierRow
