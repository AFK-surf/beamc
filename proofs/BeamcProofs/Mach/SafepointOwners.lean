/- The selector's safepoint-owner check: every Mach safepoint index was allocated while
selecting the Low instruction that `LowFunction::safepoints` assigns it
(`mach::safepoint_owners_match`, run after block selection). -/
import BeamcCore.Mach.Funs
import BeamcProofs.ScalarEval
import BeamcProofs.Opt.EscapeLoop

namespace BeamcProofs.Mach

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Ssa (bind_eq_ok)

/-- `safepoint_owner b k` packs `(b << 32) | k` into a word. -/
theorem safepoint_owner_ok (b k : Usize) :
    mach.safepoint_owner b k =
      ok ⟨(UScalar.cast .U64 b).bv <<< 32 ||| (UScalar.cast .U64 k).bv⟩ := by
  unfold mach.safepoint_owner
  simp (disch := decide) only [lift, bind_ok, ushl_lit]
  rfl

/-- A successful owner check means the tables have equal length and every entry is the
packed `(block, instr)` of the corresponding `LowerRt` safepoint. -/
theorem safepoint_owners_match_spec {owners : Slice U64} {sps : Slice lower_rt.Safepoint}
    (run : mach.safepoint_owners_match owners sps = ok true) :
    owners.val.length = sps.val.length ∧
      ∀ i (hi : i < sps.val.length) (ho : i < owners.val.length),
        mach.safepoint_owner (UScalar.cast .Usize sps.val[i].block)
          (UScalar.cast .Usize sps.val[i].instr) = ok owners.val[i] := by
  unfold mach.safepoint_owners_match at run
  dsimp only at run
  by_cases same : Slice.len owners = Slice.len sps
  · have lengths : owners.val.length = sps.val.length := by
      have := congrArg (fun n : Usize => n.val) same
      simpa [Slice.len] using this
    have neq : (Slice.len owners != Slice.len sps) = false := by simp [same]
    rw [neq] at run
    simp only [Bool.false_eq_true, ite_false] at run
    refine ⟨lengths, ?_⟩
    unfold mach.safepoint_owners_match_loop at run
    refine Opt.Escape.loop_success _
      (fun (i, ok1) => ok1 = true → ∀ j (hj : j < i.val) (hs : j < sps.val.length)
        (ho : j < owners.val.length),
        mach.safepoint_owner (UScalar.cast .Usize sps.val[j].block)
          (UScalar.cast .Usize sps.val[j].instr) = ok owners.val[j])
      (fun ok1 => ok1 = true → ∀ j (hs : j < sps.val.length) (ho : j < owners.val.length),
        mach.safepoint_owner (UScalar.cast .Usize sps.val[j].block)
          (UScalar.cast .Usize sps.val[j].instr) = ok owners.val[j])
      ?_ ?_ _ _ ?_ run rfl
    · rintro ⟨i, ok1⟩ ⟨i', ok1'⟩ inv step
      unfold mach.safepoint_owners_match_loop.body at step
      by_cases inside : i < Slice.len owners
      · simp only [inside, ite_true] at step
        have io : i.val < owners.val.length := by simpa [Slice.len] using inside
        have is : i.val < sps.val.length := lengths ▸ io
        rw [Slice.index_usize, show sps[i]? = sps.val[i.val]? from rfl,
          List.getElem?_eq_getElem is] at step
        simp only [bind_ok] at step
        rw [Slice.index_usize, show owners[i]? = owners.val[i.val]? from rfl,
          List.getElem?_eq_getElem io] at step
        simp only [bind_ok, lift, safepoint_owner_ok] at step
        obtain ⟨next, nextRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i6, i6Run, step⟩ := (bind_eq_ok _ _ _).mp step
        have i6val : i6.val = i.val + 1 := by
          obtain ⟨z, hz, hzv⟩ := uadd_ok i 1#usize (by have := owners.property; scalar_tac)
          rw [hz] at i6Run; cases Result.ok_injective i6Run; simpa using hzv
        cases Result.ok_injective step
        intro good j hj hs ho
        by_cases last : j = i.val
        · subst last
          split at nextRun
          · cases Result.ok_injective nextRun; cases good
          · rename_i equal
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at equal
            rw [safepoint_owner_ok, ← equal]
        · have earlier : j < i.val := by omega
          have kept : ok1 = true := by
            split at nextRun
            · cases Result.ok_injective nextRun; cases good
            · cases Result.ok_injective nextRun; exact good
          exact inv kept j earlier hs ho
      · simp only [inside, ite_false] at step
        have impossible := Result.ok_injective step
        cases impossible
    · rintro ⟨i, ok1⟩ y inv step good j hs ho
      unfold mach.safepoint_owners_match_loop.body at step
      by_cases inside : i < Slice.len owners
      · simp only [inside, ite_true] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        simp only [bind_ok, lift] at step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · simp only [inside, ite_false] at step
        cases Result.ok_injective step
        have : owners.val.length ≤ i.val := by
          have : ¬ i.val < owners.val.length := by simpa [Slice.len] using inside
          omega
        exact inv good j (by omega) hs ho
    · intro _ j hj
      have h0 : (0#usize : Usize).val = 0 := rfl
      omega
  · have neq : (Slice.len owners != Slice.len sps) = true := by simp [same]
    rw [neq] at run
    simp only [ite_true] at run
    cases Result.ok_injective run

end BeamcProofs.Mach

namespace BeamcProofs.Mach

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core

/-- Recording an owner only updates the owner table. -/
theorem record_safepoint_owner_shape {s s1 : mach.Sel} {i : U32}
    (run : mach.record_safepoint_owner s i = ok s1) : ∃ v, s1 = { s with sp_owner := v } := by
  unfold mach.record_safepoint_owner at run
  simp only [lift, bind_ok] at run
  split at run
  · obtain ⟨_, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    obtain ⟨⟨_, back⟩, _, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
    cases Result.ok_injective run
    exact ⟨_, rfl⟩
  · cases Result.ok_injective run
    exact ⟨s.sp_owner, rfl⟩

/-- With no `LowerRt` safepoints the owner table is empty. -/
theorem safepoint_owner_table_empty :
    mach.safepoint_owner_table (alloc.vec.Vec.new lower_rt.Safepoint).len =
      ok (alloc.vec.Vec.new U64) := by
  unfold mach.safepoint_owner_table
  simp [alloc.vec.Vec.resize, alloc.vec.Vec.new, alloc.vec.Vec.len]
  rfl

/-- Two empty tables pass the owner check. -/
theorem safepoint_owners_match_empty :
    mach.safepoint_owners_match (alloc.vec.Vec.new U64).deref
      (alloc.vec.Vec.new lower_rt.Safepoint).deref = ok true := by
  unfold mach.safepoint_owners_match mach.safepoint_owners_match_loop
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.deref]
  rw [loop]
  simp [mach.safepoint_owners_match_loop.body, Slice.len]

end BeamcProofs.Mach
