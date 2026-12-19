import BeamcProofs.CertCheck.MemReadSem

/-!
# The heap register's bump (`heap_bump_ok`; CUT-HEAP-BUMP, P3 12-19)

A CUT program bumps the heap register after an inline allocation. The cut checker accepts a write
of the heap register only as `heap0 + k` with `kc ≤ k ≤ room` (`certcheck_mach::heap_bump_ok`,
called by `heap_reg_rises` for every register write in `apply_writes`): `heap0` the heap check's
base, `room` the room it gave, `kc` the current register's offset from `heap0`. So the register
neither falls nor passes the room.

* `heap_bump_ok_spec`: what an accepted bump is, on the checker's nodes;
* `heap_bump_ok_sound`: under a valuation respecting the address shapes (`AddrVal`), the new
  register word is `ρ heap0 + kv` and the current one `ρ heap0 + kc`, with `kc ≤ kv ≤ room`.

The first hop's `HeapStep` (the register at most the `ctx` heap limit after a local step) follows
once the heap check's room is below the limit (`ρ heap0 + room ≤ heapLimit`, E2-ROOM), which the
composition of `HeapAheadX86` takes from the room's region facts.
-/

namespace BeamcProofs.CertCheck.HeapBump

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.CertCheck.MemReadSem

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-- **An accepted bump** (`heap_bump_ok` returned `true`). -/
theorem heap_bump_ok_spec {ar : Arena} {st : certcheck_mach.MState} {v : Std.U32}
    (h : certcheck_mach.heap_bump_ok ar st v = ok true) :
    st.heap0 ≠ ssa_sym.sym.NONE ∧ (0#i64 : Std.I64).val < st.room.val ∧
    ∃ (cur : Std.U32) (kc kv : Std.I64), certcheck_mach.heap_now st = ok cur ∧
      cur ≠ ssa_sym.sym.NONE ∧
      certcheck_mach.base_off ar cur = ok (st.heap0, kc) ∧
      certcheck_mach.base_off ar v = ok (st.heap0, kv) ∧ kc.val ≤ kv.val ∧ kv.val ≤ st.room.val := by
  unfold certcheck_mach.heap_bump_ok at h
  split at h
  · cases Result.ok_injective h
  rename_i h0
  split at h
  · cases Result.ok_injective h
  rename_i hr
  obtain ⟨cur, hcur, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i hcn
  obtain ⟨⟨bv, kv⟩, hv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨bc, kc⟩, hc, h⟩ := (bind_eq_ok _ _ _).mp h
  replace h : (if bv = st.heap0 then
      if bc = st.heap0 then (if kv ≥ kc then ok (decide (kv ≤ st.room)) else ok false) else ok false
    else ok false) = ok true := h
  by_cases hbv : bv = st.heap0
  · by_cases hbc : bc = st.heap0
    · by_cases hk : kv ≥ kc
      · rw [if_pos hbv, if_pos hbc, if_pos hk] at h
        have e := Result.ok_injective h
        subst hbv hbc
        have hr' : ¬ st.room.val ≤ (0#i64 : Std.I64).val := hr
        have hle : kv ≤ st.room := of_decide_eq_true e
        exact ⟨h0, by omega, cur, kc, kv, hcur, hcn, hc, hv, hk, hle⟩
      · rw [if_pos hbv, if_pos hbc, if_neg hk] at h; cases Result.ok_injective h
    · rw [if_pos hbv, if_neg hbc] at h; cases Result.ok_injective h
  · rw [if_neg hbv] at h; cases Result.ok_injective h

/-- **An accepted bump's words**: under `AddrVal`, the new register word is `ρ heap0 + kv` and
the current one `ρ heap0 + kc`, `kc ≤ kv ≤ room`. -/
theorem heap_bump_ok_sound {ρ : Std.U32 → BitVec 64} {ar : Arena} (val : AddrVal ρ ar)
    {st : certcheck_mach.MState} {v : Std.U32}
    (h : certcheck_mach.heap_bump_ok ar st v = ok true) :
    ∃ (cur : Std.U32) (kc kv : Std.I64), certcheck_mach.heap_now st = ok cur ∧
      ρ cur = ρ st.heap0 + kc.bv ∧ ρ v = ρ st.heap0 + kv.bv ∧
      kc.val ≤ kv.val ∧ kv.val ≤ st.room.val ∧ (0#i64 : Std.I64).val < st.room.val := by
  obtain ⟨-, hr, cur, kc, kv, hcur, -, hc, hv, hk, hroom⟩ := heap_bump_ok_spec h
  exact ⟨cur, kc, kv, hcur, base_off_sound val hc, base_off_sound val hv, hk, hroom, hr⟩

end BeamcProofs.CertCheck.HeapBump
