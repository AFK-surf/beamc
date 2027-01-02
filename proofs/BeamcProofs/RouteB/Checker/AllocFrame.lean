import BeamcProofs.RouteB.Checker.FrameCrawl

/-!
# The fresh-allocation word check only grows the arena (ALLOC-WORD-GROWS; LV)

`gt_alloc_word`: `path_check.alloc_word`, which looks for a tuple or a cons the path has just built, whatever it
answers, extends the arena (`ArenaFrame.Fr`). It calls itself through `field_word` one level deeper and gives up
below depth 64, so the proof is by induction on the levels left.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.AllocFrame

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.ArenaFrame
open BeamcProofs.RouteB.Checker.JustifiesFrame
open BeamcProofs.RouteB.Checker.SrcFrame

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## The writes of one allocation -/

theorem gt_alloc_at_loop1_loop0 {ar : Arena} {sLo sHi : Std.I64} {h : Std.U32} {o : Std.I64} {n : Std.Usize} {ok1 : Bool}
    {a : Std.U32} {w : Std.U8} {k : Std.Usize} :
    GT ar (certcheck_mach.path_check.alloc_at_loop1_loop0 ar sLo sHi h o n ok1 a w k) (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_at_loop1_loop0
  refine gt_loop (ga := fun (x : Arena × Bool × Std.Usize) => x.1)
    (gb := fun (y : Arena × Bool) => y.1) _ ?_ (ar, ok1, k)
  rintro ⟨ar1, b1, k1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_at_loop1_loop0.body
  kcrawl

set_option maxHeartbeats 1000000 in
theorem gt_alloc_at_loop1 {ar : Arena} {v : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)} {sLo sHi : Std.I64} {h : Std.U32}
    {o : Std.I64} {want : Slice Std.U32} {n : Std.Usize} {size : Std.I64} {first : Std.Usize}
    {seen : alloc.vec.Vec Bool} {ok1 : Bool} {i : Std.Usize} :
    GT ar (certcheck_mach.path_check.alloc_at_loop1 ar v sLo sHi h o want n size first seen ok1 i) (fun x => x.1) := by
  have j0 := @gt_alloc_at_loop1_loop0
  unfold certcheck_mach.path_check.alloc_at_loop1
  refine gt_loop (ga := fun (x : Arena × alloc.vec.Vec Bool × Bool × Std.Usize) => x.1)
    (gb := fun (y : Arena × alloc.vec.Vec Bool × Bool) => y.1) _ ?_ (ar, seen, ok1, i)
  rintro ⟨ar1, s1, b1, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_at_loop1.body
  kcrawl

theorem gt_alloc_at {ar : Arena} {ps : certcheck_mach.path_check.P} {h : Std.U32} {o : Std.I64}
    {want : Slice Std.U32} :
    GT ar (certcheck_mach.path_check.alloc_at ar ps h o want) (fun x => x.2) := by
  have j0 := @gt_alloc_at_loop1
  unfold certcheck_mach.path_check.alloc_at
  kcrawl

/-! ## The search for the allocation -/

set_option maxHeartbeats 1000000 in
theorem gt_alloc_word_loop0 {ar : Arena} {v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7 v7 v8 v9 v10 i8 i9 v11 v12 v13 v14 v15 v16 v17}
    {work : Std.U64} {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32} {c : Std.Usize} :
    GT ar (certcheck_mach.path_check.alloc_word_loop0 ar v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7 v7 v8
      v9 v10 i8 i9 v11 v12 v13 v14 v15 v16 v17 work want size found c) (fun x => x.1) := by
  have j0 := @gt_alloc_at
  unfold certcheck_mach.path_check.alloc_word_loop0
  refine gt_loop (ga := fun (x : Arena × Std.U64 × Std.U32 × Std.Usize) => x.1)
    (gb := fun (y : Arena × Std.U64 × Std.U32) => y.1) _ ?_ (ar, work, found, c)
  rintro ⟨ar1, w1, f1, c1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_word_loop0.body
  kcrawl

set_option maxHeartbeats 1000000 in
theorem gt_alloc_word_loop1 {ar : Arena} {v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7 v7 v8 v9 v10 i8 i9 v11 v12 v13 v14 v15 v16 v17}
    {work : Std.U64} {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32} {c : Std.Usize} :
    GT ar (certcheck_mach.path_check.alloc_word_loop1 ar v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7 v7 v8
      v9 v10 i8 i9 v11 v12 v13 v14 v15 v16 v17 work want size found c) (fun x => x.1) := by
  have j0 := @gt_alloc_at
  unfold certcheck_mach.path_check.alloc_word_loop1
  refine gt_loop (ga := fun (x : Arena × Std.U64 × Std.U32 × Std.Usize) => x.1)
    (gb := fun (y : Arena × Std.U64 × Std.U32) => y.1) _ ?_ (ar, work, found, c)
  rintro ⟨ar1, w1, f1, c1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_word_loop1.body
  kcrawl

set_option maxHeartbeats 1000000 in
theorem gt_alloc_word_loop2 {ar : Arena} {v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7 v7 v8 v9 v10 i8 i9 v11 v12 v13 v14 v15 v16 v17}
    {work : Std.U64} {want : alloc.vec.Vec Std.U32} {size : Std.I64} {found : Std.U32} {c : Std.Usize} :
    GT ar (certcheck_mach.path_check.alloc_word_loop2 ar v v1 l v2 v3 v4 i i1 i2 i3 i4 v5 v6 i5 i6 i7 v7 v8
      v9 v10 i8 i9 v11 v12 v13 v14 v15 v16 v17 work want size found c) (fun x => x.1) := by
  have j0 := @gt_alloc_at
  unfold certcheck_mach.path_check.alloc_word_loop2
  refine gt_loop (ga := fun (x : Arena × Std.U64 × Std.U32 × Std.Usize) => x.1)
    (gb := fun (y : Arena × Std.U64 × Std.U32) => y.1) _ ?_ (ar, work, found, c)
  rintro ⟨ar1, w1, f1, c1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_word_loop2.body
  kcrawl

/-! ## The recursion -/

/-- `alloc_word` at depth `d` only grows the arena, from every arena. -/
def AllocAt (d : Nat) : Prop :=
  ∀ (ar : Arena) (ps : certcheck_mach.path_check.P) (v depth : Std.U32) (work : Std.U64), depth.val = d →
    GT ar (certcheck_mach.path_check.alloc_word ar ps v depth work) (fun x => x.2.1)

theorem gt_field_word {depth : Std.U32} (ih : AllocAt (depth.val + 1)) {ar : Arena}
    {ps : certcheck_mach.path_check.P} {x : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.field_word ar ps x depth work) (fun x => x.2.1) := by
  unfold certcheck_mach.path_check.field_word
  refine gt_bind_pure (fun alive _ => ?_)
  dsimp only
  refine gt_bind BeamcProofs.RouteB.Checker.ArenaFrame.gt_wexpand_from ?_
  rintro ⟨w, ar1, work1⟩ -
  simp only [uncurry_apply_pair]
  split
  · exact gt_ok (Fr.refl _)
  · refine gt_bind_pure (fun i hi => ih _ _ _ _ _ ?_)
    have := UScalar.add_equiv depth 1#u32
    rw [hi] at this
    simp at this
    omega

theorem gt_field_words {depth : Std.U32} (ih : AllocAt (depth.val + 1)) {ps : certcheck_mach.path_check.P}
    {items : Slice Std.U32} : ∀ (m : Nat) {ar : Arena} {i : Std.Usize} {work : Std.U64}
      {want : alloc.vec.Vec Std.U32}, items.val.length - i.val ≤ m →
      GT ar (certcheck_mach.path_check.field_words ar ps items i depth work want) (fun x => x.2.1) := by
  intro m
  induction m with
  | zero =>
    intro ar i work want hm
    unfold certcheck_mach.path_check.field_words
    dsimp only
    rw [if_pos (by scalar_tac)]
    exact gt_ok (Fr.refl _)
  | succ m ihm =>
    intro ar i work want hm
    unfold certcheck_mach.path_check.field_words
    dsimp only
    split
    · exact gt_ok (Fr.refl _)
    · refine gt_bind_pure (fun i2 _ => ?_)
      refine gt_bind (gt_field_word ih) ?_
      rintro ⟨w, ar1, work1⟩ -
      simp only [uncurry_apply_pair]
      split
      · exact gt_ok (Fr.refl _)
      · refine gt_bind_pure (fun want1 _ => ?_)
        refine gt_bind_pure (fun i3 hi3 => ihm ?_)
        have := UScalar.add_equiv i 1#usize
        rw [hi3] at this
        simp at this
        omega

set_option maxHeartbeats 3000000 in
theorem allocAt_step {d : Nat} (hd : d ≤ 64) (ih : AllocAt (d + 1)) : AllocAt d := by
  intro ar ps v depth work e
  subst e
  have j0 := @gt_field_word depth ih
  have j1 : ∀ {ar : Arena} {ps : certcheck_mach.path_check.P} {items : Slice Std.U32} {i : Std.Usize}
      {work : Std.U64} {want : alloc.vec.Vec Std.U32},
      GT ar (certcheck_mach.path_check.field_words ar ps items i depth work want) (fun x => x.2.1) :=
    fun {_ _ _ _ _ _} => gt_field_words ih _ le_rfl
  have j2 := @gt_alloc_word_loop0
  have j3 := @gt_alloc_word_loop1
  have j4 := @gt_alloc_word_loop2
  unfold certcheck_mach.path_check.alloc_word
  kcrawl

/-- Below depth 64 the check gives up. -/
theorem allocAt_deep {d : Nat} (hd : 64 < d) : AllocAt d := by
  intro ar ps v depth work e
  unfold certcheck_mach.path_check.alloc_word
  rw [if_pos (by simp only [gt_iff_lt, UScalar.lt_equiv]; simpa [e] using hd)]
  exact gt_ok (Fr.refl _)

theorem allocAt (d : Nat) : AllocAt d := by
  have up : ∀ k d, d + k = 65 → AllocAt d := by
    intro k
    induction k with
    | zero => exact fun d h => allocAt_deep (by omega)
    | succ k ih => exact fun d h => allocAt_step (by omega) (ih (d + 1) (by omega))
  rcases Nat.lt_or_ge 64 d with h | h
  · exact allocAt_deep h
  · exact up (65 - d) d (by omega)

/-- **The fresh-allocation word check only grows the arena.** -/
theorem gt_alloc_word {ar : Arena} {ps : certcheck_mach.path_check.P} {v depth : Std.U32} {work : Std.U64} :
    GT ar (certcheck_mach.path_check.alloc_word ar ps v depth work) (fun x => x.2.1) := allocAt _ _ _ _ _ _ rfl

end BeamcProofs.RouteB.Checker.AllocFrame
