import BeamcCore.CertCheck.Funs
import BeamcProofs.Ssa.VerifyCommon

/-!
# Where a BIF key of `path_check` comes from (`TAILMFA-U1` cell 4, V5)

`check_mach_listed` hands `path` the BIF keys `bif_keys f abi` of the function: every
`CallBif` instruction and `TailCallBif` terminator of `f` whose name is BIF first, deduplicated.
`has_key_mem` and `bifKeys_origin` read that list back: a key `has_key` finds in it is the key of a
`CallBif` instruction or of a `TailCallBif` terminator of a block of `f` (`bifKeyAt_some`). Which
names such a key carries in a certified function (`F0Builtin`) is a fact about that site, not about
the list: `bif_first` is the whole BIF-first table (`resolves_to_bif`), wider than `f0Builtins`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.BifKeysOrigin

open BeamcCore.CertCheck BeamcCore.Opt
open BeamcProofs.Ssa (loop_ind sidx_ok vidx_ok push_ok add1_ok bind_eq_ok)

abbrev Key := Std.U32 × Std.U32 × Std.Usize

/-- `(a, b, c) == (x, y, z)` on `(u32, u32, usize)` is equality. -/
theorem tuple_eq_true {t x : Key}
    (h : TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq core.cmp.PartialEqU32 core.cmp.PartialEqU32
      core.cmp.PartialEqUsize t x = ok true) : t = x := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨x, y, z⟩ := x
  simp only [TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq, _root_.TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq,
    core.cmp.PartialEqU32, core.cmp.PartialEqUsize, bind_ok] at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2
      simp only [ok.injEq] at h
      simp_all
    · simp at h
  · simp at h

/-- **`has_key` finds only members.** -/
theorem has_key_mem {keys : Slice Key} {x : Key}
    (h : certcheck_mach.path_check.has_key keys x = ok true) : x ∈ keys.val := by
  unfold certcheck_mach.path_check.has_key certcheck_mach.path_check.has_key_loop at h
  refine (loop_ind _ (fun (z : Std.Usize × Bool) => keys.val.length - z.1.val)
    (fun z => z.2 = true → x ∈ keys.val) (fun r => r = true → x ∈ keys.val) ?_ _ _
    (by simp) h) rfl
  rintro ⟨i, found⟩ hI
  constructor
  · intro y hy
    simp only [certcheck_mach.path_check.has_key_loop.body] at hy
    split at hy
    · split at hy
      · simp at hy; subst hy; exact hI
      · simp only [bind_eq_ok] at hy
        obtain ⟨_, _, _, _, _, _, hy⟩ := hy
        simp at hy
    · simp at hy; subst hy; exact hI
  · intro z hz
    simp only [certcheck_mach.path_check.has_key_loop.body] at hz
    split at hz
    · rename_i hlt
      split at hz
      · simp at hz
      · rw [bind_eq_ok] at hz; obtain ⟨t, ht, hz⟩ := hz
        rw [bind_eq_ok] at hz; obtain ⟨f1, hf1, hz⟩ := hz
        rw [bind_eq_ok] at hz; obtain ⟨i2, hi2, hz⟩ := hz
        simp at hz; subst hz
        obtain ⟨hil, rfl⟩ := sidx_ok _ _ _ ht
        have hv := add1_ok _ _ hi2
        have hlt' : i.val < keys.val.length := by simpa using hlt
        refine ⟨fun hf => ?_, by simp only; omega⟩
        simp only at hf; subst hf
        rw [← tuple_eq_true hf1]; exact List.getElem_mem _
    · simp at hz

/-- **`bif_key_at` gives a key only at a `CallBif` instruction or a `TailCallBif` terminator.** -/
theorem bifKeyAt_some {blk : ssa.SsaBlock} {k : Std.Usize} {key : Key}
    (h : certcheck_mach.path_check.bif_key_at blk k = ok (some key)) :
    (∃ (_ : k.val < blk.instrs.val.length), ∃ d m f args e,
        blk.instrs.val[k.val] = .CallBif d m f args e ∧ key = (m, f, args.len)) ∨
      (∃ m f args, blk.term = .TailCallBif m f args ∧ key = (m, f, args.len)) := by
  unfold certcheck_mach.path_check.bif_key_at at h
  dsimp only at h
  split at h
  · left
    rw [bind_eq_ok] at h; obtain ⟨si, hsi, h⟩ := h
    obtain ⟨hk, rfl⟩ := vidx_ok _ _ _ hsi
    refine ⟨hk, ?_⟩
    generalize blk.instrs.val[k.val] = ins at h ⊢
    cases ins with
    | CallBif d m f args e =>
      simp only [ok.injEq, Option.some.injEq] at h
      exact ⟨d, m, f, args, e, rfl, h.symm⟩
    | _ => simp at h
  · right
    generalize hterm : blk.term = term at h
    cases term with
    | TailCallBif m f args =>
      simp only [ok.injEq, Option.some.injEq] at h
      exact ⟨m, f, args, rfl, h.symm⟩
    | _ => simp at h

/-- **The keys one block adds come from its `bif_key_at`.** -/
theorem blockBifKeys_origin {blk : ssa.SsaBlock} {abi : certcheck_mach.path_check.Abi}
    {out out' : alloc.vec.Vec Key} {k : Std.Usize}
    (h : certcheck_mach.path_check.block_bif_keys_loop blk abi out k = ok out') :
    ∀ x ∈ out'.val, x ∈ out.val ∨ ∃ j, certcheck_mach.path_check.bif_key_at blk j = ok (some x) := by
  unfold certcheck_mach.path_check.block_bif_keys_loop at h
  refine loop_ind _ (fun (z : alloc.vec.Vec Key × Std.Usize) => blk.instrs.val.length + 1 - z.2.val)
    (fun z => ∀ x ∈ z.1.val, x ∈ out.val ∨
      ∃ j, certcheck_mach.path_check.bif_key_at blk j = ok (some x))
    (fun r => ∀ x ∈ r.val, x ∈ out.val ∨
      ∃ j, certcheck_mach.path_check.bif_key_at blk j = ok (some x)) ?_ _ _
    (fun x hx => .inl hx) h
  rintro ⟨o, j⟩ hI
  constructor
  · intro y hy
    simp only [certcheck_mach.path_check.block_bif_keys_loop.body] at hy
    split at hy
    · simp only [bind_eq_ok] at hy
      obtain ⟨_, _, _, _, _, _, _, _, hy⟩ := hy
      simp at hy
    · simp at hy; subst hy; exact hI
  · intro z hz
    simp only [certcheck_mach.path_check.block_bif_keys_loop.body] at hz
    split at hz
    · rename_i hle
      rw [bind_eq_ok] at hz; obtain ⟨key, hkey, hz⟩ := hz
      rw [bind_eq_ok] at hz; obtain ⟨b, hb, hz⟩ := hz
      rw [bind_eq_ok] at hz; obtain ⟨o1, ho1, hz⟩ := hz
      rw [bind_eq_ok] at hz; obtain ⟨j1, hj1, hz⟩ := hz
      simp at hz; subst hz
      have hv := add1_ok _ _ hj1
      have hle' : j.val ≤ blk.instrs.val.length := by simpa using hle
      refine ⟨fun x hx => ?_, by simp only; omega⟩
      simp only at hx
      split at ho1
      · rename_i hbt
        rw [bind_eq_ok] at ho1; obtain ⟨t, ht, ho1⟩ := ho1
        rw [push_ok _ _ _ ho1] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hI x hx
        · simp at hx; subst hx
          -- `new_bif_key` returned true only for `some key`
          cases key with
          | none =>
            simp [certcheck_mach.path_check.new_bif_key] at hb
            subst hb; simp at hbt
          | some kk =>
            simp [core.option.Option.unwrap_or, lift] at ht
            subst ht
            exact .inr ⟨j, hkey⟩
      · simp at ho1; subst ho1; exact hI x hx
    · simp at hz

/-- **The keys of `bif_keys` come from the blocks' `bif_key_at`.** -/
theorem bifKeys_origin {f : ssa.SsaFunction} {abi : certcheck_mach.path_check.Abi}
    {keys : alloc.vec.Vec Key} (h : certcheck_mach.path_check.bif_keys f abi = ok keys) :
    ∀ x ∈ keys.val, ∃ blk ∈ f.blocks.val, ∃ j,
      certcheck_mach.path_check.bif_key_at blk j = ok (some x) := by
  unfold certcheck_mach.path_check.bif_keys certcheck_mach.path_check.bif_keys_loop at h
  refine loop_ind _ (fun (z : alloc.vec.Vec Key × Std.Usize) => f.blocks.val.length - z.2.val)
    (fun z => ∀ x ∈ z.1.val, ∃ blk ∈ f.blocks.val, ∃ j,
      certcheck_mach.path_check.bif_key_at blk j = ok (some x))
    (fun r => ∀ x ∈ r.val, ∃ blk ∈ f.blocks.val, ∃ j,
      certcheck_mach.path_check.bif_key_at blk j = ok (some x)) ?_ _ _
    (by intro x hx; simp [alloc.vec.Vec.new] at hx) h
  rintro ⟨o, b⟩ hI
  constructor
  · intro y hy
    simp only [certcheck_mach.path_check.bif_keys_loop.body] at hy
    split at hy
    · simp only [bind_eq_ok] at hy
      obtain ⟨_, _, _, _, _, _, hy⟩ := hy
      simp at hy
    · simp at hy; subst hy; exact hI
  · intro z hz
    simp only [certcheck_mach.path_check.bif_keys_loop.body] at hz
    split at hz
    · rename_i hlt
      rw [bind_eq_ok] at hz; obtain ⟨sb, hsb, hz⟩ := hz
      rw [bind_eq_ok] at hz; obtain ⟨o1, ho1, hz⟩ := hz
      rw [bind_eq_ok] at hz; obtain ⟨b1, hb1, hz⟩ := hz
      simp at hz; subst hz
      obtain ⟨hbl, rfl⟩ := vidx_ok _ _ _ hsb
      have hv := add1_ok _ _ hb1
      refine ⟨fun x hx => ?_, by simp only; omega⟩
      rcases blockBifKeys_origin ho1 x hx with hx | ⟨j, hj⟩
      · exact hI x hx
      · exact ⟨_, List.getElem_mem _, j, hj⟩
    · simp at hz

/-- **A key `has_key` finds in `bif_keys f abi` is a `CallBif` instruction's or a `TailCallBif`
terminator's** (`TAILMFA-U1` cell 4, the list half). -/
theorem key_origin {f : ssa.SsaFunction} {abi : certcheck_mach.path_check.Abi}
    {keys : alloc.vec.Vec Key} (hk : certcheck_mach.path_check.bif_keys f abi = ok keys)
    {x : Key} (h : certcheck_mach.path_check.has_key (alloc.vec.Vec.deref keys) x = ok true) :
    ∃ blk ∈ f.blocks.val,
      (∃ (k : Nat) (_ : k < blk.instrs.val.length), ∃ d m g args e,
          blk.instrs.val[k] = .CallBif d m g args e ∧ x = (m, g, args.len)) ∨
        (∃ m g args, blk.term = .TailCallBif m g args ∧ x = (m, g, args.len)) := by
  have mem := has_key_mem h
  simp only [BeamcProofs.Ssa.deref_val] at mem
  obtain ⟨blk, hblk, j, hj⟩ := bifKeys_origin hk x mem
  refine ⟨blk, hblk, ?_⟩
  rcases bifKeyAt_some hj with ⟨hjk, d, m, g, args, e, hi, rfl⟩ | hr
  · exact .inl ⟨j.val, hjk, d, m, g, args, e, hi, rfl⟩
  · exact .inr hr

end BeamcProofs.RouteB.Checker.BifKeysOrigin
