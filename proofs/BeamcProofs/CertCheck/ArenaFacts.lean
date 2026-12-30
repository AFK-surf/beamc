import BeamcProofs.CertCheck.LoopSamples
import BeamcProofs.Ssa.VerifyCommon
import BeamcProofs.CertCheck.Eval

/-!
# The extracted arena (`ssa_sym::sym::Arena`): what soundness needs (rule 5 foundation)

From `= ok`, no hash-table invariant (P1's table, items 1–2):
* `grow_eq`: `grow` only rewrites `table` (nodes, fresh, overflow kept);
* `intern_ok`: `intern` keeps the old nodes as a prefix, keeps `overflow` once set, and when it
  does not overflow the returned id names `n` (an existing equal node, or `n` pushed at the end);
* `get_ok`: `get` reads `nodes`.
Hash-consing (no duplicate nodes) is not needed: only completeness and speed depend on it.
-/

namespace BeamcProofs.CertCheck.ArenaFacts

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok)

open scoped BeamcProofs.CertCheck.Eval

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena
abbrev Node := BeamcCore.Opt.ssa_sym.sym.Node

theorem get_ok {ar : Arena} {x : Std.U32} {n : Node}
    (h : ssa_sym.sym.Arena.get ar x = ok n) : ar.nodes.val[x.val]? = some n := by
  unfold ssa_sym.sym.Arena.get at h
  obtain ⟨i, hi, h⟩ := (bind_eq_ok _ _ _).mp h
  have hiv : i.val = x.val := by
    have e := Result.ok_injective hi
    rw [← e]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  obtain ⟨hlt, rfl⟩ := vidx_ok _ _ _ h
  rw [← hiv]
  exact List.getElem?_eq_getElem hlt

/-- **`grow` only rewrites the table.** -/
theorem grow_eq {ar ar' : Arena} (h : ssa_sym.sym.Arena.grow ar = ok ar') :
    ar'.nodes = ar.nodes ∧ ar'.fresh = ar.fresh ∧ ar'.overflow = ar.overflow := by
  unfold ssa_sym.sym.Arena.grow at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  subst e
  exact ⟨rfl, rfl, rfl⟩

theorem max_nodes_eq : ssa_sym.sym.MAX_NODES = ok 1048576#usize := by
  unfold ssa_sym.sym.MAX_NODES
  certcheck_eval

/-- **`intern` is sound** (from `= ok`): the old nodes stay a prefix, `overflow` stays set once
set, and without overflow the id names `n`. -/
theorem intern_ok {ar ar' : Arena} {n : Node} {id : Std.U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) :
    ar.nodes.val <+: ar'.nodes.val ∧ (ar.overflow = true → ar'.overflow = true) ∧
      (ar'.overflow = false → ar'.nodes.val[id.val]? = some n) := by
  unfold ssa_sym.sym.Arena.intern at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ar1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  -- `ar1`: `ar` grown or `ar`
  have h1 : ar1.nodes = ar.nodes ∧ ar1.overflow = ar.overflow := by
    split at hg
    · obtain ⟨e1, -, e3⟩ := grow_eq hg; exact ⟨e1, e3⟩
    · have e := Result.ok_injective hg; subst e; exact ⟨rfl, rfl⟩
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨slot1, found⟩, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  have probe := BeamcProofs.CertCheck.Samples.intern_probe hloop
  replace h : (if found != ssa_sym.sym.NONE then ok (found, ar1) else do
      let i7 := alloc.vec.Vec.len ar1.nodes
      let i8 ← ssa_sym.sym.MAX_NODES
      if i7 >= i8 then ok (0#u32, { ar1 with overflow := true })
      else do
        let i9 := alloc.vec.Vec.len ar1.nodes
        let id ← lift (UScalar.cast .U32 i9)
        let v ← alloc.vec.Vec.push ar1.nodes n
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) ar1.table slot1
        let v1 := index_mut_back id
        ok (id, { ar1 with nodes := v, table := v1 })) = ok (id, ar') := h
  split at h
  · rename_i hf
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨by rw [h1.1], fun ho => by rw [h1.2]; exact ho, fun _ => ?_⟩
    rcases probe with hn | hv
    · exact absurd hn (by simpa using hf)
    · exact hv
  · obtain ⟨i8, hi8, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [max_nodes_eq] at hi8
    have hi8' := (Result.ok_injective hi8).symm
    subst hi8'
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨by rw [h1.1], fun _ => rfl, fun hc => by simp at hc⟩
    · rename_i hsmall
      obtain ⟨id', hid, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, back⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have hv' := push_ok _ _ _ hv
      have hidv : id'.val = ar1.nodes.val.length := by
        have e := Result.ok_injective hid
        rw [← e]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
      refine ⟨?_, fun ho => by rw [h1.2] at *; exact ho, fun _ => ?_⟩
      · show ar.nodes.val <+: v.val
        rw [hv', ← h1.1]
        exact List.prefix_append _ _
      · show v.val[id'.val]? = some n
        rw [hv', hidv]
        simp

/-- **What `intern` changes in the node list**: nothing, or `n` pushed; the fresh counter is kept. -/
theorem intern_nodes {ar ar' : Arena} {n : Node} {id : Std.U32}
    (h : ssa_sym.sym.Arena.intern ar n = ok (id, ar')) :
    (ar'.nodes.val = ar.nodes.val ∨ ar'.nodes.val = ar.nodes.val ++ [n]) ∧ ar'.fresh = ar.fresh := by
  unfold ssa_sym.sym.Arena.intern at h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ar1, hg, h⟩ := (bind_eq_ok _ _ _).mp h
  have h1 : ar1.nodes = ar.nodes ∧ ar1.fresh = ar.fresh := by
    split at hg
    · obtain ⟨e1, e2, -⟩ := grow_eq hg; exact ⟨e1, e2⟩
    · have e := Result.ok_injective hg; subst e; exact ⟨rfl, rfl⟩
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨⟨slot1, found⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
  replace h : (if found != ssa_sym.sym.NONE then ok (found, ar1) else do
      let i7 := alloc.vec.Vec.len ar1.nodes
      let i8 ← ssa_sym.sym.MAX_NODES
      if i7 >= i8 then ok (0#u32, { ar1 with overflow := true })
      else do
        let i9 := alloc.vec.Vec.len ar1.nodes
        let id ← lift (UScalar.cast .U32 i9)
        let v ← alloc.vec.Vec.push ar1.nodes n
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) ar1.table slot1
        let v1 := index_mut_back id
        ok (id, { ar1 with nodes := v, table := v1 })) = ok (id, ar') := h
  split at h
  · have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨Or.inl (by rw [h1.1]), h1.2⟩
  · obtain ⟨i8, -, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨Or.inl (by rw [h1.1]), h1.2⟩
    · obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨v, hv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, -, h⟩ := (bind_eq_ok _ _ _).mp h
      have e := Result.ok_injective h
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨Or.inr ?_, h1.2⟩
      show v.val = _
      rw [push_ok _ _ _ hv, h1.1]
end BeamcProofs.CertCheck.ArenaFacts
