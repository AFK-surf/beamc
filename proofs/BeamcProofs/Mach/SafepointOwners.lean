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

/-- For an in-range `(block, instr)` the packed owner is `block * 2^32 + instr`. -/
theorem safepoint_owner_val {b k : Usize} (hb : b.val < 2 ^ 32) (hk : k.val < 2 ^ 32) :
    ∃ o, mach.safepoint_owner b k = ok o ∧ o.val = b.val * 2 ^ 32 + k.val := by
  refine ⟨_, safepoint_owner_ok b k, ?_⟩
  have cb : (UScalar.cast .U64 b).val = b.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  have ck : (UScalar.cast .U64 k).val = k.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  show ((UScalar.cast .U64 b).bv <<< 32 ||| (UScalar.cast .U64 k).bv).toNat = _
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change (UScalar.cast .U64 b).val * 2 ^ 32 % 2 ^ 64 ||| (UScalar.cast .U64 k).val = _
  rw [cb, ck, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hk, Nat.shiftLeft_eq]

/-- Packing is injective on in-range `(block, instr)` pairs, so an owner word names exactly
one Low instruction. -/
theorem safepoint_owner_injective {b k b' k' : Usize} {o : U64}
    (hb : b.val < 2 ^ 32) (hk : k.val < 2 ^ 32) (hb' : b'.val < 2 ^ 32) (hk' : k'.val < 2 ^ 32)
    (run : mach.safepoint_owner b k = ok o) (run' : mach.safepoint_owner b' k' = ok o) :
    b.val = b'.val ∧ k.val = k'.val := by
  obtain ⟨o1, r1, v1⟩ := safepoint_owner_val hb hk
  obtain ⟨o2, r2, v2⟩ := safepoint_owner_val hb' hk'
  rw [run] at r1; rw [run'] at r2
  cases Result.ok_injective r1; cases Result.ok_injective r2
  omega

/-- Below `u32::MAX` in both components the packed owner is never the `u64::MAX` sentinel. -/
theorem safepoint_owner_ne_max {b k : Usize} {o : U64}
    (hb : b.val < 2 ^ 32 - 1) (hk : k.val < 2 ^ 32 - 1)
    (run : mach.safepoint_owner b k = ok o) : o.val ≠ core.num.U64.MAX.val := by
  obtain ⟨o1, r1, v1⟩ := safepoint_owner_val (b := b) (k := k) (by omega) (by omega)
  rw [run] at r1; cases Result.ok_injective r1
  have : core.num.U64.MAX.val = 2 ^ 64 - 1 := rfl
  omega

/-- A successful owner check means the tables have equal length and every entry is the
packed `(block, instr)` of the corresponding `LowerRt` safepoint, and never the `u64::MAX`
sentinel `record_safepoint_owner` writes for an out-of-range position. -/
theorem safepoint_owners_match_spec {owners : Slice U64} {sps : Slice lower_rt.Safepoint}
    (run : mach.safepoint_owners_match owners sps = ok true) :
    owners.val.length = sps.val.length ∧
      ∀ i (hi : i < sps.val.length) (ho : i < owners.val.length),
        owners.val[i] ≠ core.num.U64.MAX ∧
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
        (ho : j < owners.val.length), owners.val[j] ≠ core.num.U64.MAX ∧
        mach.safepoint_owner (UScalar.cast .Usize sps.val[j].block)
          (UScalar.cast .Usize sps.val[j].instr) = ok owners.val[j])
      (fun ok1 => ok1 = true → ∀ j (hs : j < sps.val.length) (ho : j < owners.val.length),
        owners.val[j] ≠ core.num.U64.MAX ∧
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
          · rename_i notMax
            split at nextRun
            · cases Result.ok_injective nextRun; cases good
            · rename_i equal
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at equal
              exact ⟨notMax, by rw [safepoint_owner_ok, ← equal]⟩
        · have earlier : j < i.val := by omega
          have kept : ok1 = true := by
            split at nextRun
            · cases Result.ok_injective nextRun; cases good
            · split at nextRun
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
  -- Each store is `index_mut` then `{ s with sp_owner := back v }`; destructuring the pair
  -- lets the `let (_, back)` reduce, so `ok_injective` never unifies against a stuck match
  -- over the large `Sel` record.
  split at run
  · split at run
    · split at run
      · obtain ⟨_, -, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
        obtain ⟨⟨_, _⟩, -, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
        try dsimp only at run
        cases Result.ok_injective run
        exact ⟨_, rfl⟩
      · obtain ⟨⟨_, _⟩, -, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
        try dsimp only at run
        cases Result.ok_injective run
        exact ⟨_, rfl⟩
    · obtain ⟨⟨_, _⟩, -, run⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp run
      try dsimp only at run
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

/-- The owner check pins the recorder: if `record_safepoint_owner` packed an in-range
`(cur_b, cur_k)` (out of range it writes `u64::MAX`, which the check rejects) and the check
matched that word against a `LowerRt` safepoint, the safepoint names exactly that block and
instruction. -/
theorem safepoint_owner_check_pins {b k : Usize} {o : U64} {sp : lower_rt.Safepoint}
    (hb : b.val < 2 ^ 32) (hk : k.val < 2 ^ 32)
    (written : mach.safepoint_owner b k = ok o)
    (matched : mach.safepoint_owner (UScalar.cast .Usize sp.block)
      (UScalar.cast .Usize sp.instr) = ok o) :
    b.val = sp.block.val ∧ k.val = sp.instr.val := by
  have cb : (UScalar.cast .Usize sp.block).val = sp.block.val := by scalar_tac
  have ck : (UScalar.cast .Usize sp.instr).val = sp.instr.val := by scalar_tac
  have := safepoint_owner_injective hb hk (by rw [cb]; scalar_tac) (by rw [ck]; scalar_tac)
    written matched
  omega


/-- With no owners and nothing skipped the published owner table is empty. -/
theorem retained_safepoint_owners_of_nil {owners : Slice U64} {skipped : Slice U32}
    (ho : owners.val = []) (hs : skipped.val = []) :
    mach.retained_safepoint_owners owners skipped = ok (alloc.vec.Vec.new U64) := by
  have hl : Slice.len owners = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, ho]
  unfold mach.retained_safepoint_owners
  simp only [hl]
  have hk : alloc.vec.from_elem_global core.clone.CloneBool true 0#usize =
      ok (alloc.vec.Vec.new Bool) := by
    unfold alloc.vec.from_elem_global alloc.vec.from_elem List.clone
    show Std.bind (List.mapM_with_length _ (List.replicate 0 true)) _ = _
    simp only [List.replicate, List.mapM_with_length, pure, bind_tc_ok, bind_ok]
  rw [hk, bind_ok]
  unfold mach.retained_safepoint_owners_loop0
  rw [loop]
  simp [mach.retained_safepoint_owners_loop0.body, Slice.len, hs]
  unfold mach.retained_safepoint_owners_loop1
  rw [loop]
  simp [mach.retained_safepoint_owners_loop1.body, Slice.len, ho]
  rfl

theorem retained_safepoint_owners_empty :
    mach.retained_safepoint_owners (alloc.vec.Vec.new U64).deref
      (alloc.vec.Vec.new U32).deref = ok (alloc.vec.Vec.new U64) :=
  retained_safepoint_owners_of_nil rfl rfl

end BeamcProofs.Mach
