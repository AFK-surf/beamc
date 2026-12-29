import BeamcProofs.CertCheck.BarrierRow
import BeamcProofs.RouteB.Checker.MacroPred
import BeamcProofs.RouteB.E2.ApplyMfaProd

/-!
# The op of a resolver's call

`E2.ResOp` is the producer's reading of a resolver's call (`CallFunc` on the packed thunk, `CallRt ApplyMfa`),
`CutWhole.ResolverCallee` the machine's: they agree (`callee_of_resOp`, `resOp_of_callee`). A resolver signals an
exception by `0` (`exc_resolver`), `CallRt ApplyMfa` by its row of `RT_ENTRIES` (`rt_row_applyMfa`).
-/

namespace BeamcProofs.RouteB.Checker.ResolverOp

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (EndOp)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.E2 (ResOp)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

/-! ## The row -/

private theorem loop_run {State Output : Type} (body : State → Result (ControlFlow State Output))
    (remaining : State → Nat) (invariant : State → Prop) (result : Output → Prop)
    (step : ∀ state, invariant state → (∃ out, body state = ok (.done out) ∧ result out) ∨
      ∃ next, body state = ok (.cont next) ∧ invariant next ∧ remaining next < remaining state) :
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

/-- What the check after a resolver reads of a row. -/
private def ResRow (r : BeamcCore.Verify.mach_verify.linear.table.RtEntry) : Prop :=
  r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Resolver ∧ r.fail_sentinel = some 0#u64

private theorem rt_entries_raw :
    ∃ a, mach_verify.linear.table.RT_ENTRIES = ok a ∧ a.val.length = 20 ∧
      (∀ j, j < 14 → ∃ e, a.val[j]? = some e ∧
        e.key ≠ BeamcCore.Mach.abi_names.native_thunk.NativeThunk.ApplyMfa) ∧
      (∃ e, a.val[14]? = some e ∧ e.key = BeamcCore.Mach.abi_names.native_thunk.NativeThunk.ApplyMfa ∧ ResRow e) ∧
      (∀ j, j < 7 → ∃ e, a.val[j]? = some e ∧
        e.key ≠ BeamcCore.Mach.abi_names.native_thunk.NativeThunk.ApplyFun) ∧
      (∃ e, a.val[7]? = some e ∧ e.key = BeamcCore.Mach.abi_names.native_thunk.NativeThunk.ApplyFun ∧ ResRow e) := by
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
  refine ⟨_, rfl, by simp [Array.make], ?_, by simp [Array.make, ResRow], ?_, by simp [Array.make, ResRow]⟩
  · intro j hj
    have cs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
        j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
    rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Array.make]
  · intro j hj
    have cs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases cs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Array.make]

private theorem nt_ne (x t : BeamcCore.Mach.abi_names.native_thunk.NativeThunk) (h : x ≠ t) :
    abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq x t = ok false := by
  cases x <;> cases t <;> first
    | exact absurd rfl h
    | simp (config := { decide := true })
        [abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq, read_discriminant,
          BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]

private theorem nt_self (t : BeamcCore.Mach.abi_names.native_thunk.NativeThunk) :
    abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq t t = ok true := by
  cases t <;> simp (config := { decide := true })
    [abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq, read_discriminant,
      BeamcCore.Mach.abi_names.native_thunk.NativeThunk.read_discriminant]

private theorem rt_row_at (t : BeamcCore.Mach.abi_names.native_thunk.NativeThunk) (idx : Nat) (hidx : idx < 20)
    {a : Array BeamcCore.Verify.mach_verify.linear.table.RtEntry 20#usize}
    (hA : mach_verify.linear.table.RT_ENTRIES = ok a) (hlen : a.val.length = 20)
    (hne : ∀ j, j < idx → ∃ e, a.val[j]? = some e ∧ e.key ≠ t)
    (heq : ∃ e, a.val[idx]? = some e ∧ e.key = t ∧ ResRow e) :
    ∃ r, mach_verify.linear.table.rt_row t = ok (some r) ∧
      r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Resolver ∧ r.fail_sentinel = some 0#u64 := by
  obtain ⟨et, het, kt, rt⟩ := heq
  have body : ∀ (i : Usize) e, i.val < 20 → a.val[i.val]? = some e →
      mach_verify.linear.table.rt_row_loop.body t i =
      (do
        let b ← abi_names.native_thunk.NativeThunk.Insts.CoreCmpPartialEqNativeThunk.eq e.key t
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
  obtain ⟨out, run, hout⟩ := loop_run
    (fun i1 => mach_verify.linear.table.rt_row_loop.body t i1)
    (fun i => 20 - i.val) (fun i => i.val ≤ idx) (fun r => r = some et) (by
      intro i hi
      by_cases h : i.val = idx
      · left
        refine ⟨some et, ?_, rfl⟩
        rw [body i et (by omega) (by rw [h]; exact het)]
        simp only [kt, nt_self, bind_ok, ↓reduceIte]
      · right
        obtain ⟨e, he, hk⟩ := hne i.val (by omega)
        obtain ⟨n, hn, hnv⟩ := next_usize i (by scalar_tac)
        refine ⟨n, ?_, by omega, by omega⟩
        rw [body i e (by omega) he]
        simp only [nt_ne _ _ hk, bind_ok, Bool.false_eq_true, ↓reduceIte, hn]) 0#usize
    (by simp)
  exact ⟨et, by rw [run, hout], rt.1, rt.2⟩

/-- **`ApplyMfa`'s row**: a resolver's, whose failure value is `0`. -/
theorem rt_row_applyMfa :
    ∃ r, mach_verify.linear.table.rt_row BeamcCore.Mach.abi_names.native_thunk.NativeThunk.ApplyMfa = ok (some r) ∧
      r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Resolver ∧ r.fail_sentinel = some 0#u64 := by
  obtain ⟨a, hA, hlen, hne, heq, -, -⟩ := rt_entries_raw
  exact rt_row_at _ 14 (by omega) hA hlen hne heq

/-- **`ApplyFun`'s row**: a resolver's, whose failure value is `0`. -/
theorem rt_row_applyFun :
    ∃ r, mach_verify.linear.table.rt_row BeamcCore.Mach.abi_names.native_thunk.NativeThunk.ApplyFun = ok (some r) ∧
      r.result = BeamcCore.Verify.mach_verify.linear.table.RtResult.Resolver ∧ r.fail_sentinel = some 0#u64 := by
  obtain ⟨a, hA, hlen, -, -, hne, heq⟩ := rt_entries_raw
  exact rt_row_at _ 7 (by omega) hA hlen hne heq

private theorem index_of {α : Type} {v : alloc.vec.Vec α} {i : Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, alloc.vec.Vec.getElem?_Nat_eq, h]

/-- **A resolver signals an exception by `0`.** -/
theorem exc_resolver {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction} {q : Usize}
    {op : beamc_core.mach.MachOp} (hat : mf.ops.val[q.val]? = some op) (h : ResOp op) :
    mach_verify.segprod.call_exc_value p mf q 0#u64 = ok true := by
  unfold mach_verify.segprod.call_exc_value
  rw [index_of hat]
  rcases h with ⟨f, n, hf, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · simp [hf]
  · obtain ⟨r, hr, h1, h2⟩ := rt_row_applyMfa
    simp only [bind_ok]
    unfold mach_verify.segprod.rt_exc_value abi_names.native_thunk.NativeThunk.from_rt
    simp only [bind_ok, hr, h1, h2]
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU64,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU64.eq,
      read_discriminant, liftFun2]
  · obtain ⟨r, hr, h1, h2⟩ := rt_row_applyFun
    simp only [bind_ok]
    unfold mach_verify.segprod.rt_exc_value abi_names.native_thunk.NativeThunk.from_rt
    simp only [bind_ok, hr, h1, h2]
    simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.PartialEqU64,
      BeamcCore.LowerRt.core.option.Option.Insts.CoreCmpPartialEqOption.eq, core.cmp.impls.PartialEqU64.eq,
      read_discriminant, liftFun2]

/-! ## The callee -/

variable {World : Type} {P : WProg World}

/-- **What the machine calls at a resolver's op.** -/
theorem callee_of_resOp (thunk : ∀ f, mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f →
    P.tbl.thunkOf f.val = some .applyMfaPacked) {g pc : Nat} {op : beamc_core.mach.MachOp} (ho : ResOp op)
    (h : P.prog.opAt g pc = some op) : ∃ cal, P.tbl.calleeAt P.prog g pc = some cal ∧ ResolverCallee cal := by
  rcases ho with ⟨f, n, hf, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact ⟨_, by simp [MachEv.AbiTable.calleeAt, h, thunk f hf], .inl rfl⟩
  · exact ⟨_, by simp [MachEv.AbiTable.calleeAt, h], .inr (.inl rfl)⟩
  · exact ⟨_, by simp [MachEv.AbiTable.calleeAt, h], .inr (.inr rfl)⟩

/-- **The op of a resolver the machine calls.** `uniq`: the packed thunk's id is the resolver's only. -/
theorem resOp_of_callee (uniq : ∀ f : U32, P.tbl.thunkOf f.val = some .applyMfaPacked →
    mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f) {g pc : Nat} {cal : MachEv.Callee}
    (hc : P.tbl.calleeAt P.prog g pc = some cal) (hr : ResolverCallee cal) :
    ∃ op, P.prog.opAt g pc = some op ∧ ResOp op := by
  unfold MachEv.AbiTable.calleeAt at hc
  split at hc
  · rename_i sym n hop
    cases hc
    rcases hr with h | h | h <;> cases h
    · exact ⟨_, hop, .inr (.inl ⟨n, rfl⟩)⟩
    · exact ⟨_, hop, .inr (.inr ⟨n, rfl⟩)⟩
  · cases hc
    rcases hr with h | h | h <;> cases h
  · rename_i f n hop
    obtain ⟨k, hk, e⟩ := Option.map_eq_some_iff.mp hc
    subst e
    rcases hr with h | h | h <;> cases h
    exact ⟨_, hop, .inl ⟨f, n, uniq f hk, rfl⟩⟩
  · cases hc

theorem notEnd {op : beamc_core.mach.MachOp} (h : ResOp op) : ¬ EndOp op := by
  rcases h with ⟨_, _, -, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact id

end BeamcProofs.RouteB.Checker.ResolverOp
