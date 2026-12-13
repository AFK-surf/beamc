import BeamcCore.CertCheck.Funs
import BeamcProofs.Opt.EscapeLoop
import BeamcProofs.CertCheck.Tactics

/-! Calibration samples for the certcheck soundness estimate (P2, 12-13): partial-correctness
facts of five extracted loops, read off `= ok` with `loop_success` (no termination needed). -/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.Samples

open BeamcCore.CertCheck
open BeamcProofs.Opt.Escape (loop_success)

theorem sidx_ok {α} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    ∃ hi : i.val < s.val.length, x = s.val[i.val] := by
  unfold Slice.index_usize at h
  rcases hx : s.val[i.val]? with _ | y
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h; simp at h
  · have : s[i]? = s.val[i.val]? := rfl
    rw [this, hx] at h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    exact ⟨hi, (Result.ok_injective h).symm⟩

local macro "peel" h:ident : tactic =>
  `(tactic| (obtain ⟨_, _, $h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp $h))

local macro "stepeq" h:ident : tactic =>
  `(tactic| simp only [Result.ok.injEq, ControlFlow.cont.injEq, ControlFlow.done.injEq,
    Prod.mk.injEq] at $h:ident)

/-! ### Sample 1 (scan): `contains` -/

theorem contains_sound {xs : Slice Std.U32} {x : Std.U32} {b : Bool}
    (h : certcheck.contains xs x = ok b) : b = true → x ∈ xs.val := by
  unfold certcheck.contains certcheck.contains_loop at h
  refine loop_success _ (fun s => s.1 = true → x ∈ xs.val) (fun b => b = true → x ∈ xs.val)
    ?_ ?_ _ _ (by simp) h
  · rintro ⟨found, i⟩ ⟨found', i'⟩ inv step
    unfold certcheck.contains_loop.body at step
    dsimp only at step
    simp only at inv ⊢
    split at step
    · obtain ⟨v, hv, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      obtain ⟨hlt, rfl⟩ := sidx_ok hv
      split at step
      · rename_i heq
        peel step; peel step
        simp at step
        obtain ⟨rfl, -⟩ := step
        intro _
        rw [← heq]
        exact List.getElem_mem hlt
      · obtain ⟨w, hw, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        peel step
        simp at step
        rw [← step.1, ← Result.ok_injective hw]
        exact inv
    · simp at step
  · rintro ⟨found, i⟩ y inv step
    unfold certcheck.contains_loop.body at step
    dsimp only at step
    simp only at step inv
    split at step
    · peel step
      split at step <;> (peel step; peel step; simp at step)
    · simp at step
      subst step
      exact inv

/-! ### Sample 2 (scan): `sorted_strict` -/

theorem sorted_strict_sound {xs : Slice Std.U32} (h : certcheck.sorted_strict xs = ok true) :
    ∀ k (hk : k + 1 < xs.val.length), xs.val[k] < xs.val[k + 1] := by
  unfold certcheck.sorted_strict certcheck.sorted_strict_loop at h
  -- invariant: if still ok, every adjacent pair below i is increasing; i ≥ 1
  refine loop_success _ (fun s => 1 ≤ s.2.val ∧ (s.1 = true →
      ∀ k (hk : k + 1 < xs.val.length), k + 1 < s.2.val → xs.val[k] < xs.val[k + 1]))
    (fun b => b = true → ∀ k (hk : k + 1 < xs.val.length), xs.val[k] < xs.val[k + 1])
    ?_ ?_ _ _ ⟨by simp, by intro _ k _ hk; simp at hk⟩ h rfl
  · rintro ⟨ok1, i⟩ ⟨ok2, i'⟩ ⟨one, inv⟩ step
    unfold certcheck.sorted_strict_loop.body at step
    dsimp only at step
    simp only at inv one ⊢
    split at step
    · rename_i hlen
      split at step
      · rename_i hok
        obtain ⟨j, hj, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨a, ha, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨c, hc, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨hja, rfl⟩ := sidx_ok ha
        obtain ⟨hic, rfl⟩ := sidx_ok hc
        have jv : j.val = i.val - 1 := by
          have := UScalar.sub_equiv i 1#usize; rw [hj] at this; simp at this; omega
        obtain ⟨o, ho, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨i5, hi5, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        simp at step
        obtain ⟨rfl, rfl⟩ := step
        have i5v : i5.val = i.val + 1 := by
          have := UScalar.add_equiv i 1#usize; rw [hi5] at this; simp at this; omega
        refine ⟨by omega, ?_⟩
        intro okk k hk hlt
        split at ho
        · simp at ho; subst ho; cases okk
        · rename_i hge
          simp at ho; subst ho
          by_cases kk : k + 1 < i.val
          · exact inv hok k hk kk
          · have : k = j.val := by omega
            subst this
            have : j.val + 1 = i.val := by omega
            simp only [this]
            simp only [ge_iff_le, not_le] at hge
            exact hge
      · simp at step
    · simp at step
  · rintro ⟨ok1, i⟩ y ⟨one, inv⟩ step
    unfold certcheck.sorted_strict_loop.body at step
    dsimp only at step
    simp only at inv one
    split at step
    · rename_i hlen
      split at step
      · peel step; peel step; peel step; peel step; peel step; simp at step
      · simp at step; subst step; intro t; cases t; rename_i hf; simp_all
    · rename_i hlen
      simp at step; subst step
      intro t k hk
      exact inv t k hk (by simp [Slice.len] at hlen; omega)

/-! ### Sample 3 (scan, binary search): `has_sorted` (acceptance direction) -/

theorem has_sorted_sound {xs : Slice Std.U32} {v : Std.U32} (h : certcheck.has_sorted xs v = ok true) :
    v ∈ xs.val := by
  unfold certcheck.has_sorted certcheck.has_sorted_loop at h
  refine loop_success _ (fun s => s.2.2 = true → v ∈ xs.val) (fun b => b = true → v ∈ xs.val)
    ?_ ?_ _ _ (by simp) h rfl
  · rintro ⟨lo, hi, found⟩ ⟨lo', hi', found'⟩ inv step
    unfold certcheck.has_sorted_loop.body at step
    dsimp only at step
    simp only at inv ⊢
    split at step
    · split at step
      · simp at step
      · peel step; peel step; peel step
        obtain ⟨x, hx, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨hlt, rfl⟩ := sidx_ok hx
        split at step
        · rename_i heq
          simp at step
          obtain ⟨-, -, rfl⟩ := step
          intro _; rw [← heq]; exact List.getElem_mem hlt
        · split at step
          · peel step; simp at step; obtain ⟨-, -, rfl⟩ := step; exact inv
          · simp at step; obtain ⟨-, -, rfl⟩ := step; exact inv
    · simp at step
  · rintro ⟨lo, hi, found⟩ y inv step
    unfold certcheck.has_sorted_loop.body at step
    dsimp only at step
    simp only at inv
    split at step
    · split at step
      · simp at step; subst step; exact inv
      · peel step; peel step; peel step; peel step
        split at step
        · simp at step
        · split at step
          · peel step; simp at step
          · simp at step
    · simp at step; subst step; exact inv

/-! ### Sample 4 (arena, 32 loop bodies): `Arena.grow` keeps the nodes -/

theorem grow_nodes {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : ssa_sym.sym.Arena.grow a = ok a') : a'.nodes = a.nodes := by
  unfold ssa_sym.sym.Arena.grow at h
  obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  subst e
  rfl

/-! ### Sample 5 (arena, hash-cons probe loop): `Arena.intern` -/

set_option maxHeartbeats 4000000 in
theorem node_eq_true {a b : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ssa_sym.sym.Node.Insts.CoreCmpPartialEqNode.eq a b = ok true) : a = b := by
  unfold ssa_sym.sym.Node.Insts.CoreCmpPartialEqNode.eq at h
  cases a <;> cases b <;> simp_all [read_discriminant, BeamcCore.Opt.ssa_sym.sym.Node.read_discriminant,
    core.cmp.impls.PartialEqU32.eq, core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU16.eq,
    core.cmp.impls.PartialEqU64.eq, core.cmp.impls.PartialEqI64.eq, core.cmp.impls.PartialEqBool.eq,
    lift] <;> (try (obtain ⟨_, _⟩ := h)) <;> (try simp_all) <;> (try decide) <;>
    (try (split_ifs at h <;> simp_all))

theorem intern_probe {v : alloc.vec.Vec BeamcCore.Opt.ssa_sym.sym.Node} {t : alloc.vec.Vec Std.U32}
    {n : BeamcCore.Opt.ssa_sym.sym.Node} {size slot slot' : Std.Usize} {found : Std.U32}
    (h : ssa_sym.sym.Arena.intern_loop v t n size slot ssa_sym.sym.NONE true = ok (slot', found)) :
    found = ssa_sym.sym.NONE ∨ v.val[found.val]? = some n := by
  unfold ssa_sym.sym.Arena.intern_loop at h
  refine loop_success _ (fun s => s.2.1 = ssa_sym.sym.NONE ∨ v.val[s.2.1.val]? = some n)
    (fun r => r.2 = ssa_sym.sym.NONE ∨ v.val[r.2.val]? = some n) ?_ ?_ _ _ (.inl rfl) h
  · rintro ⟨sl, fd, se⟩ ⟨sl', fd', se'⟩ inv step
    unfold ssa_sym.sym.Arena.intern_loop.body at step
    dsimp only at step
    simp only at inv ⊢
    split at step
    · obtain ⟨e, he, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      split at step
      · stepeq step; rw [← step.2.1]; exact inv
      · obtain ⟨i, hi, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨n1, hn1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        split at step
        · rename_i hbt
          stepeq step
          obtain ⟨-, rfl, -⟩ := step
          right
          obtain ⟨inside, hn1v⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hn1
          have ival : i.val = e.val := by
            have hi' := Result.ok_injective (show lift (UScalar.cast .Usize e) = ok i from hi)
            rw [← hi']
            scalar_tac
          subst hbt
          rw [← node_eq_true hb, ← ival, hn1v]
          exact List.getElem?_eq_getElem inside
        · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          stepeq step; rw [← step.2.1]; exact inv
    · simp at step
  · rintro ⟨sl, fd, se⟩ y inv step
    unfold ssa_sym.sym.Arena.intern_loop.body at step
    dsimp only at step
    split at step
    · obtain ⟨e, he, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      split at step
      · simp at step
      · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
        split at step
        · simp at step
        · obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
          simp at step
    · stepeq step; subst step; exact inv

/-! ### Tactic check: a tuple-pattern `let` (`block_edges`' second loop) -/

theorem block_edges_loop1_step {ts : alloc.vec.Vec (BeamcCore.Opt.ssa.BlockId × Std.Usize)}
    {out out' : alloc.vec.Vec Std.U32} {k k' : Std.Usize}
    (h : opt_verify.cut.block_edges_loop1.body ts out k = ok (cont (out', k'))) :
    k'.val = k.val + 1 := by
  unfold opt_verify.cut.block_edges_loop1.body at h
  dsimp only at h
  split at h
  · peel_bind h as ⟨bi, _⟩
    peel_bind h
    peel_bind h with hk
    ok_inj h
    obtain ⟨-, rfl⟩ := h
    have := UScalar.add_equiv k 1#usize
    rw [hk] at this
    simp at this
    omega
  · ok_inj h

end BeamcProofs.CertCheck.Samples
