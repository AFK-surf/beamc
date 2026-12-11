/-
`check_atoms` is sound (V1b; `Stmt.imageAtoms`, with `Image.ofCompiled` (A) and `machAtoms_of_run`
(A)): when the validator's atom-table check (`encode::verify::meta::check_atoms` /
`atom_rows`) accepts, the compiled program's `atom_table` is the Mach program's, name for name.
-/
import BeamcCore.Verify.Funs
import BeamcProofs.ScalarEval

open Aeneas Aeneas.Std Result
set_option maxHeartbeats 1000000

namespace BeamcProofs.EncodeVerify.Atoms

open beamc_core BeamcCore.Mach BeamcCore.Verify BeamcProofs

private theorem bind_eq_ok {α β} (x : Result α) (g : α → Result β) (y : β) :
    Std.bind x g = ok y ↔ ∃ a, x = ok a ∧ g a = ok y := by
  cases x with
  | ret a => simp
  | vis e k => simp
  | div => simp

private theorem idx_some {α} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]'h) := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  have e : v[i.val]? = v.val[i.val]? := rfl
  rw [e, List.getElem?_eq_getElem h]

private theorem str_ne_eq (a b : String) :
    core.cmp.PartialEq.ne.trait_default alloc.string.String.Insts.CoreCmpPartialEqString a b
      = ok (!(a == b)) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    alloc.string.String.Insts.CoreCmpPartialEqString.eq]
  cases hab : (a == b) <;> simp_all

theorem rows_loop_eq (v v1 : alloc.vec.Vec String) (t : Slice Std.U8) (n blob : Std.Usize)
    (ok1 : Bool) (k : Std.Usize) :
    encode.verify.meta.atom_rows_loop v v1 t n blob ok1 k =
      (do
        let r ← encode.verify.meta.atom_rows_loop.body v v1 t n blob ok1 k
        match r with
        | .cont (a, b) => encode.verify.meta.atom_rows_loop v v1 t n blob a b
        | .done x => ok x) := by
  conv => lhs; unfold encode.verify.meta.atom_rows_loop; rw [loop]
  dsimp only
  congr 1
  funext r
  cases r with
  | cont x => obtain ⟨a, b⟩ := x; unfold encode.verify.meta.atom_rows_loop; rfl
  | done x => rfl

/-- One row: the loop at `k` continues at `k + 1` with a flag that is `true` only if the flag
was and row `k` holds the same name in both tables. -/
theorem rows_step (v v1 : alloc.vec.Vec String) (t : Slice Std.U8) (n blob : Std.Usize)
    (ok1 : Bool) (k : Std.Usize) (r : Bool) (hv : n.val ≤ v.val.length)
    (hv1 : n.val ≤ v1.val.length) (hlt : k.val < n.val)
    (h : encode.verify.meta.atom_rows_loop v v1 t n blob ok1 k = ok r) :
    ∃ (ok2 : Bool) (k1 : Std.Usize), k1.val = k.val + 1 ∧
      encode.verify.meta.atom_rows_loop v v1 t n blob ok2 k1 = ok r ∧
      (ok2 = true → ok1 = true ∧ v1.val[k.val]? = v.val[k.val]?) := by
  rw [rows_loop_eq] at h
  have hl : k < n := hlt
  have hn : n.val ≤ UScalar.max .Usize := by scalar_tac
  have h1 : (1#usize : Std.Usize).val = 1 := by simp
  obtain ⟨k1, hk1, vk1⟩ := uadd_ok k 1#usize (by rw [h1]; omega)
  rw [h1] at vk1
  simp only [encode.verify.meta.atom_rows_loop.body, hl, ite_true,
    idx_some v1 k (by omega), idx_some v k (by omega), str_ne_eq, bind_ok] at h
  have e1 : v1.val[k.val]? = some (v1.val[k.val]'(by omega)) := List.getElem?_eq_getElem _
  have e2 : v.val[k.val]? = some (v.val[k.val]'(by omega)) := List.getElem?_eq_getElem _
  cases hab : (v1.val[k.val]'(by omega) == v.val[k.val]'(by omega))
  · simp only [hab, Bool.not_false, ite_true, bind_ok, hk1] at h
    exact ⟨false, k1, vk1, h, by simp⟩
  · simp only [hab, Bool.not_true, ite_false, Bool.false_eq_true] at h
    obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨ok2, hok2, hcf⟩ := (bind_eq_ok _ _ _).mp hcf
    rw [hk1] at hcf
    simp only [bind_ok] at hcf
    cases Result.ok_injective hcf
    simp only at h
    obtain ⟨s2, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
    obtain ⟨b1, -, hok2⟩ := (bind_eq_ok _ _ _).mp hok2
    refine ⟨ok2, k1, vk1, h, fun h2 => ⟨?_, by rw [e1, e2, beq_iff_eq.mp hab]⟩⟩
    cases b1 <;> simp at hok2 <;> simp_all

/-- The loop answers `true` only if its flag was `true` and every row from `k` on holds the
same name in both tables. -/
theorem rows_loop_sound (v v1 : alloc.vec.Vec String) (t : Slice Std.U8) (n blob : Std.Usize)
    (hv : n.val ≤ v.val.length) (hv1 : n.val ≤ v1.val.length) :
    ∀ m (k : Std.Usize) (ok1 : Bool), k.val + m = n.val →
      encode.verify.meta.atom_rows_loop v v1 t n blob ok1 k = ok true →
      ok1 = true ∧ ∀ j, k.val ≤ j → j < n.val → v1.val[j]? = v.val[j]? := by
  intro m
  induction m with
  | zero =>
    intro k ok1 hk h
    rw [rows_loop_eq] at h
    have : ¬ (k < n) := by intro hc; have : k.val < n.val := hc; omega
    simp only [encode.verify.meta.atom_rows_loop.body, this, ite_false, bind_ok] at h
    exact ⟨(Result.ok_injective h), fun j h1 h2 => absurd h2 (by omega)⟩
  | succ m ih =>
    intro k ok1 hk h
    obtain ⟨ok2, k1, vk1, h', hrow⟩ := rows_step v v1 t n blob ok1 k true hv hv1 (by omega) h
    obtain ⟨hok2, hrest⟩ := ih k1 ok2 (by omega) h'
    obtain ⟨hok1, hk⟩ := hrow hok2
    refine ⟨hok1, fun j h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · rw [← e]; exact hk
    · exact hrest j (by omega) h2

/-- **`atom_rows` is sound**: accepted, the compiled program's atom table is the Mach program's. -/
theorem atom_rows_sound (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (t : Slice Std.U8) (h : encode.verify.meta.atom_rows prog out t = ok (.Ok ())) :
    out.atom_table.val = prog.atom_table.val := by
  unfold encode.verify.meta.atom_rows at h
  dsimp only at h
  obtain ⟨o, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨ce, -, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  split at h
  · obtain ⟨ce, -, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  rename_i hlen
  obtain ⟨i3, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨i4, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨ce, -, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h
  obtain ⟨blob, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨ok1, hloop, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · rename_i hok
    subst hok
    have hn : out.atom_table.val.length = prog.atom_table.val.length := by
      have h' := hlen
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h'
      have := congrArg UScalar.val h'
      simpa [alloc.vec.Vec.len] using this
    have hl : (alloc.vec.Vec.len prog.atom_table).val = prog.atom_table.val.length := by
      simp [alloc.vec.Vec.len]
    obtain ⟨-, hall⟩ := rows_loop_sound prog.atom_table out.atom_table t _ blob (by omega)
      (by omega) (alloc.vec.Vec.len prog.atom_table).val 0#usize true (by simp) hloop
    apply List.ext_getElem?
    intro j
    by_cases hj : j < prog.atom_table.val.length
    · exact hall j (by simp) (by omega)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · obtain ⟨ce, -, h⟩ := (bind_eq_ok _ _ _).mp h; simp at h

/-- **`check_atoms` is sound**: when the validator's atom-table check accepts `out` for `prog`,
`out.atom_table` is `prog.atom_table`. -/
theorem check_atoms_sound (prog : mach.PhysMachProgram) (out : encode.CompiledProgram)
    (h : encode.verify.meta.check_atoms prog out = ok (.Ok ())) :
    out.atom_table.val = prog.atom_table.val := by
  unfold encode.verify.meta.check_atoms at h
  obtain ⟨r, -, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · obtain ⟨s, -, h⟩ := (bind_eq_ok _ _ _).mp h
    exact atom_rows_sound prog out s h
  · rename_i residual
    exfalso
    cases residual with
    | Ok n => cases n
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      simp at h

end BeamcProofs.EncodeVerify.Atoms
