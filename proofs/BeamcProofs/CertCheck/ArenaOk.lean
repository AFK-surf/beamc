import BeamcProofs.CertCheck.LoopSamples

/-!
# The extracted arena's frame (RULES "Arena foundation"; L1, P1 12-14 16:10)

What soundness needs of the extracted hash-consing arena `ssa_sym::sym::Arena`, and nothing about
its hash table (only completeness and speed depend on that):

* `intern_ok`: `intern ar n = ok (id, ar')` keeps the old nodes as a prefix, and either the
  returned id names `n` in the new arena or the overflow flag is set; a set flag stays set.
* `get_ok`: `get ar id = ok x` reads node `id`.
* `intern_small`: `MAX_NODES = 2^20` keeps the arena at most `2^20` nodes (`intern_small32`:
  `≤ 2^32 - 1`).
* `intern_map`: the same frame through any node map `g` (the word arena `wArena`, built from
  `ofExtracted` / `ofExtractedLeaf`, is `ar.nodes.val.map g`).

`grow` only rebuilds the table; the probe loop only reads `nodes` (`intern_probe`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.ArenaOk

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)

/-- `grow` keeps the nodes and the overflow flag. -/
theorem grow_frame {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} (h : ssa_sym.sym.Arena.grow ar = ok ar') :
    ar'.nodes = ar.nodes ∧ ar'.overflow = ar.overflow := by
  unfold ssa_sym.sym.Arena.grow at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  exact ⟨rfl, rfl⟩

theorem vec_push_val {α} {v : alloc.vec.Vec α} {x : α} {w : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  try dsimp only at h
  split at h
  · rw [← Result.ok_injective h]; simp
  · simp at h

/-- **`intern_ok`**: the old nodes are a prefix of the new; the returned id names `n` unless the
arena overflowed; overflow is sticky. -/
theorem intern_ok {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    {id : Std.U32} (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar'.overflow = true ∨ ar'.nodes.val[id.val]? = some n) ∧
      (ar.overflow = true → ar'.overflow = true) := by
  unfold ssa_sym.sym.Arena.intern at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨self1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  have keep : self1.nodes = ar.nodes ∧ self1.overflow = ar.overflow := by
    split at hs1
    · exact grow_frame hs1
    · cases Result.ok_injective hs1; exact ⟨rfl, rfl⟩
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨slot1, found⟩, hl, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  have probe := BeamcProofs.CertCheck.Samples.intern_probe hl
  change (if (found != ssa_sym.sym.NONE) = true then ok (found, self1) else _) = ok (id, ar') at h
  split at h
  · rename_i hne
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨by rw [keep.1], .inr ?_, by rw [keep.2]; exact id⟩
    rcases probe with e | e
    · subst e; simp at hne
    · exact e
  · obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨by simp [keep.1], .inl rfl, fun _ => rfl⟩
    · rename_i hlt
      obtain ⟨idv, hid, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, back⟩, hm, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have vv := vec_push_val hv
      have bound : self1.nodes.val.length < 2 ^ 20 := by
        have e8 : i8.val ≤ 2 ^ 20 := by
          unfold ssa_sym.sym.MAX_NODES at hi8
          have hs := Usize.ShiftLeft_IScalar_spec 1#usize 20#i32 (by decide) (by
            have hp := System.Platform.numBits_eq
            first
            | (rcases hp with hp | hp <;> simp [Usize.numBits, UScalarTy.numBits, hp])
            | (simp [Usize.numBits, UScalarTy.numBits]; omega)
            | scalar_tac)
          rw [hi8, WP.spec_ok] at hs
          rw [hs.1]
          exact (Nat.mod_le _ _).trans (by simp [Nat.shiftLeft_eq])
        have : ¬ (alloc.vec.Vec.len self1.nodes).val ≥ i8.val := by
          first | exact hlt | simpa using hlt
        have l : (alloc.vec.Vec.len self1.nodes).val = self1.nodes.val.length := by
          simp [alloc.vec.Vec.len]
        omega
      have idval : idv.val = self1.nodes.val.length := by
        have e1 : UScalar.cast .U32 (alloc.vec.Vec.len self1.nodes) = idv := by
          first | exact Result.ok_injective hid | (simp only [lift] at hid; exact Result.ok_injective hid)
        rw [← e1, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp [alloc.vec.Vec.len]; omega)]
        simp [alloc.vec.Vec.len]
      refine ⟨?_, .inr ?_, fun o => by rw [← keep.2] at o; exact o⟩
      · show ar.nodes.val <+: v.val
        rw [vv, keep.1]; exact List.prefix_append _ _
      · show v.val[idv.val]? = some n
        rw [vv, idval]; simp

/-- **`intern_small`** (Rust `MAX_NODES = 2^20`): `intern` keeps an arena of at most `2^20` nodes
at most `2^20` (it appends only below the bound, else sets the overflow flag), so the node ids stay
far below `NONE` (`ar.nodes.length ≤ 2^32 - 1`, `intern_small32`). -/
theorem intern_small {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    {id : Std.U32} (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar'))
    (hs : ar.nodes.val.length ≤ 2 ^ 20) : ar'.nodes.val.length ≤ 2 ^ 20 := by
  unfold ssa_sym.sym.Arena.intern at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨self1, hs1, h⟩ := (bind_eq_ok _ _ _).mp h
  have keep : self1.nodes = ar.nodes := by
    split at hs1
    · exact (grow_frame hs1).1
    · cases Result.ok_injective hs1; rfl
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨slot1, found⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  try dsimp only at h
  change (if (found != ssa_sym.sym.NONE) = true then ok (found, self1) else _) = ok (id, ar') at h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [keep]; exact hs
  · obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      show self1.nodes.val.length ≤ _
      rw [keep]; exact hs
    · rename_i hlt
      obtain ⟨idv, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, back⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      try dsimp only at h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have vv := vec_push_val hv
      have bound : self1.nodes.val.length < 2 ^ 20 := by
        have e8 : i8.val ≤ 2 ^ 20 := by
          unfold ssa_sym.sym.MAX_NODES at hi8
          have hs := Usize.ShiftLeft_IScalar_spec 1#usize 20#i32 (by decide) (by
            have hp := System.Platform.numBits_eq
            first
            | (rcases hp with hp | hp <;> simp [Usize.numBits, UScalarTy.numBits, hp])
            | (simp [Usize.numBits, UScalarTy.numBits]; omega)
            | scalar_tac)
          rw [hi8, WP.spec_ok] at hs
          rw [hs.1]
          exact (Nat.mod_le _ _).trans (by simp [Nat.shiftLeft_eq])
        have : ¬ (alloc.vec.Vec.len self1.nodes).val ≥ i8.val := by
          first | exact hlt | simpa using hlt
        have l : (alloc.vec.Vec.len self1.nodes).val = self1.nodes.val.length := by
          simp [alloc.vec.Vec.len]
        omega
      show v.val.length ≤ _
      rw [vv]; simp; omega

/-- `intern_small` as the bound the checker's id arithmetic needs (`SumVal.small`). -/
theorem intern_small32 {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    {id : Std.U32} (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar'))
    (hs : ar.nodes.val.length ≤ 2 ^ 20) : ar'.nodes.val.length ≤ 4294967295 :=
  (intern_small h hs).trans (by norm_num)

/-- **`get_ok`**: `get` reads node `id`. -/
theorem get_ok {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {id : Std.U32}
    {x : BeamcCore.Opt.ssa_sym.sym.Node} (h : ssa_sym.sym.Arena.get ar id = ok x) :
    ar.nodes.val[id.val]? = some x := by
  unfold ssa_sym.sym.Arena.get at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ h
  have ei : UScalar.cast .Usize id = i := by
    first | exact Result.ok_injective hi | (simp only [lift] at hi; exact Result.ok_injective hi)
  have iv : i.val = id.val := by
    rw [← ei]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  rw [← iv]
  exact List.getElem?_eq_getElem hlt

/-- **The frame through a node map** (the word arena is `ar.nodes.val.map g`, `g` =
`ofExtracted` / `ofExtractedLeaf`): the old word arena is a prefix of the new, and without overflow
the returned id names `g n`. -/
theorem intern_map {α} (g : BeamcCore.Opt.ssa_sym.sym.Node → α) {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} {id : Std.U32} (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar'))
    (noOvf : ar'.overflow = false) :
    ar.nodes.val.map g <+: ar'.nodes.val.map g ∧ (ar'.nodes.val.map g)[id.val]? = some (g n) := by
  obtain ⟨pre, named, -⟩ := intern_ok h
  refine ⟨pre.map g, ?_⟩
  rcases named with o | e
  · rw [noOvf] at o; cases o
  · rw [List.getElem?_map, e]; rfl

/-- Overflow, once set, stays set along a chain of interns. -/
theorem intern_overflow {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    {id : Std.U32} (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) (noOvf : ar'.overflow = false) :
    ar.overflow = false := by
  obtain ⟨-, -, sticky⟩ := intern_ok h
  cases hov : ar.overflow
  · rfl
  · rw [sticky hov] at noOvf; cases noOvf

end BeamcProofs.CertCheck.ArenaOk
