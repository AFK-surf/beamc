import BeamcProofs.SsaSym.SrcWalk
import BeamcProofs.RouteB.Checker.ArenaFrame

/-! # The exit / cut-end arena frame (rules 10–11)

`ExitWords` and `EndLoc` read words through `vword_at` (→ `wexpand` / `alloc_word`) and nodes through
`src_val`; both only append to the arena. This adds, on top of `ArenaFrame`'s `Fr` / `GT` and arena
primitives, the frames of `src_val` (`gt_src_val`), of `alloc_word` (the `gcrawl` crawler over its
loops) and of `vword_at` (`gt_vword_at`), plus `fr_down` (an accepted later arena gives the earlier
one's no-overflow and mirror prefix). Ported from LV's `U1Frame` / `Rule6Args` on the
`int/u1-on-joint4` line; the rule-6 pairing and `exc_decide` halves are not needed here.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.ExitFrame

open BeamcCore.CertCheck
open BeamcProofs.SsaSym (NONE)
open BeamcProofs.SsaSym.Ext (absArena iteB_t iteB_f iteP_t iteP_f src_val_ov src_val_prefix)
open BeamcProofs.RouteB.Cut.Wexpand (Grows imm_grows' intern_grows add_grows wexpandFrameThm)
open BeamcProofs.RouteB.Checker.ArenaFrame

theorem gt_src_val {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {u : U32} :
    GT ar (certcheck_mach.path_check.src_val ar f ps u) (fun x => x.2) := by
  rintro ⟨i, ar'⟩ h
  exact ⟨src_val_ov h, fun nov bd => src_val_prefix h nov bd⟩

/-! ## The crawler -/

set_option hygiene false in
/-- Take apart the latest bound result `xx` one pair at a time, only when it is a product (an
`Arena`, a scalar or a `Bool` is left alone). -/
elab "gsplitxx" : tactic => Lean.Elab.Tactic.withMainContext do
  let some d := (← Lean.getLCtx).findFromUserName? `xx | throwError "gsplitxx: no xx"
  let t ← Lean.Meta.whnfR (← Lean.instantiateMVars d.type)
  unless t.isAppOfArity ``Prod 2 do throwError "gsplitxx: xx is not a pair"
  Lean.Elab.Tactic.evalTactic (← `(tactic| rcases xx with ⟨_, xx⟩))


syntax "gcrawl" : tactic

set_option hygiene false in
/-- Walk an extracted body: leaves keep the current arena, known calls frame it (in a bind or in
tail position), compound binds are walked recursively, other binds keep it, `if` / `match` /
`let` are split. `sFW`, `sFWS` are the recursion hypotheses of the `alloc_word` block, when in
scope. -/
macro_rules
  | `(tactic| gcrawl) => `(tactic| repeat' (first
    | exact gt_ok (Fr.refl _)
    | assumption
    | exact gt_imm | exact gt_intern | exact gt_add | exact gt_wexpand | exact gt_src_val
    | apply sp1 | apply sp2 | apply sFW | apply sFWS | apply sAWn | apply sRec
    | (refine gt_bind ?hm (fun xx _ => ?_); case hm => first
        | exact gt_imm | exact gt_intern | exact gt_add | exact gt_wexpand | exact gt_src_val
        | apply sp1 | apply sp2 | apply sFW | apply sFWS)
    | (refine gt_bind_fst ?hm (fun xx _ => ?_); case hm => (gcrawl; done))
    | (refine gt_bind_snd ?hm (fun xx _ => ?_); case hm => (gcrawl; done))
    | (refine gt_bind_snd1 ?hm (fun xx _ => ?_); case hm => (gcrawl; done))
    | (refine gt_bind_pure (fun xx _ => ?_))
    | gsplitxx
    | (simp only [uncurry_apply_pair])
    | split
    | dsimp only))

/-! ## `alloc_at` -/

theorem gt_aal1l0 {ar : Arena} {h : U32} {o : I64} {n : Usize} {ok1 : Bool} {a : U32} {w : U8}
    {k : Usize} :
    GT ar (certcheck_mach.path_check.alloc_at_loop1_loop0 ar h o n ok1 a w k) (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_at_loop1_loop0
  refine gt_loop (ga := fun (x : Arena × Bool × Usize) => x.1)
    (gb := fun (y : Arena × Bool) => y.1) _ ?_ (ar, ok1, k)
  rintro ⟨ar1, ok2, k1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_at_loop1_loop0.body
  gcrawl

theorem gt_aal1 {ar : Arena} {v : alloc.vec.Vec (U32 × U8 × U32)} {h : U32} {o : I64}
    {want : Slice U32} {n : Usize} {size : I64} {first : Usize} {seen : alloc.vec.Vec Bool}
    {ok1 : Bool} {i : Usize} :
    GT ar (certcheck_mach.path_check.alloc_at_loop1 ar v h o want n size first seen ok1 i)
      (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_at_loop1
  have sp1 := @gt_aal1l0
  refine gt_loop (ga := fun (x : Arena × alloc.vec.Vec Bool × Bool × Usize) => x.1)
    (gb := fun (y : Arena × alloc.vec.Vec Bool × Bool) => y.1) _ ?_ (ar, seen, ok1, i)
  rintro ⟨ar1, seen1, ok2, i1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_at_loop1.body
  gcrawl

theorem gt_alloc_at {ar : Arena} {ps : certcheck_mach.path_check.P} {h : U32} {o : I64}
    {want : Slice U32} :
    GT ar (certcheck_mach.path_check.alloc_at ar ps h o want) (fun x => x.2) := by
  have sp1 := @gt_aal1
  unfold certcheck_mach.path_check.alloc_at
  gcrawl

/-! ## `alloc_word`'s loops -/

set_option maxHeartbeats 1000000 in
theorem gt_awl0 {ar : Arena} {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec Bool}
    {l : certcheck_word.Lits} {v2 : alloc.vec.Vec (U32 × U32 × Bool × U32)}
    {v3 : alloc.vec.Vec certcheck_mach.path_check.Bar} {i i1 i2 : Usize} {i3 i4 : U32}
    {v4 : alloc.vec.Vec (U32 × U32 × Usize)} {v5 : alloc.vec.Vec (U32 × U8 × U32)} {i5 i6 : U32} {i7 : I64}
    {v6 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)} {v7 : alloc.vec.Vec (U32 × Bool)}
    {v8 v9 : alloc.vec.Vec U32} {v10 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)}
    {work : U64} {want : alloc.vec.Vec U32}
    {size : I64} {found : U32} {c : Usize} :
    GT ar (certcheck_mach.path_check.alloc_word_loop0 ar v v1 l v2 v3 i i1 i2 i3 i4 v4 v5 i5 i6 i7 v6
      v7 v8 v9 v10 work want size found c) (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_word_loop0
  have sp1 := @gt_alloc_at
  refine gt_loop (ga := fun (x : Arena × U64 × U32 × Usize) => x.1)
    (gb := fun (y : Arena × U64 × U32) => y.1) _ ?_ (ar, work, found, c)
  rintro ⟨ar1, work1, found1, c1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_word_loop0.body
  gcrawl

set_option maxHeartbeats 1000000 in
theorem gt_awl1 {ar : Arena} {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec Bool}
    {l : certcheck_word.Lits} {v2 : alloc.vec.Vec (U32 × U32 × Bool × U32)}
    {v3 : alloc.vec.Vec certcheck_mach.path_check.Bar} {i i1 i2 : Usize} {i3 i4 : U32}
    {v4 : alloc.vec.Vec (U32 × U32 × Usize)} {v5 : alloc.vec.Vec (U32 × U8 × U32)} {i5 i6 : U32} {i7 : I64}
    {v6 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)} {v7 : alloc.vec.Vec (U32 × Bool)}
    {v8 v9 : alloc.vec.Vec U32} {v10 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)}
    {work : U64} {want : alloc.vec.Vec U32}
    {size : I64} {found : U32} {c : Usize} :
    GT ar (certcheck_mach.path_check.alloc_word_loop1 ar v v1 l v2 v3 i i1 i2 i3 i4 v4 v5 i5 i6 i7 v6
      v7 v8 v9 v10 work want size found c) (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_word_loop1
  have sp1 := @gt_alloc_at
  refine gt_loop (ga := fun (x : Arena × U64 × U32 × Usize) => x.1)
    (gb := fun (y : Arena × U64 × U32) => y.1) _ ?_ (ar, work, found, c)
  rintro ⟨ar1, work1, found1, c1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_word_loop1.body
  gcrawl

/-! ## The `alloc_word` / `field_words` / `field_word` block

Induction on `9 - depth` (`alloc_word` returns at once past depth 8; `field_word` calls it one
deeper), and on the items left for `field_words`. -/

def AWs (depth : U32) : Prop := ∀ (ar : Arena) (ps : certcheck_mach.path_check.P) (v : U32) (work : U64),
  GT ar (certcheck_mach.path_check.alloc_word ar ps v depth work) (fun x => x.2.1)

def FWs (depth : U32) : Prop := ∀ (ar : Arena) (ps : certcheck_mach.path_check.P) (x : U32) (work : U64),
  GT ar (certcheck_mach.path_check.field_word ar ps x depth work) (fun x => x.2.1)

def FWSs (depth : U32) : Prop := ∀ (ar : Arena) (ps : certcheck_mach.path_check.P) (items : Slice U32)
  (i : Usize) (work : U64) (want : alloc.vec.Vec U32),
  GT ar (certcheck_mach.path_check.field_words ar ps items i depth work want) (fun x => x.2.1)

theorem aw_big {depth : U32} (hd : depth > 8#u32) : AWs depth := by
  intro ar ps v work
  unfold certcheck_mach.path_check.alloc_word
  rw [if_pos hd]
  exact gt_ok (Fr.refl _)

theorem fw_of {depth : U32}
    (sAWn : ∀ i, depth + 1#u32 = ok i → ∀ (ar : Arena) (ps : certcheck_mach.path_check.P)
      (v : U32) (work : U64),
      GT ar (certcheck_mach.path_check.alloc_word ar ps v i work) (fun x => x.2.1)) :
    FWs depth := by
  intro ar ps x work
  unfold certcheck_mach.path_check.field_word
  gcrawl

theorem fws_of {depth : U32} (sFW : FWs depth) : FWSs depth := by
  suffices H : ∀ (n : Nat) (ar : Arena) (ps : certcheck_mach.path_check.P) (items : Slice U32)
      (i : Usize) (work : U64) (want : alloc.vec.Vec U32), (Slice.len items).val - i.val ≤ n →
      GT ar (certcheck_mach.path_check.field_words ar ps items i depth work want) (fun x => x.2.1) by
    intro ar ps items i work want
    exact H _ ar ps items i work want le_rfl
  intro n
  induction n with
  | zero =>
    intro ar ps items i work want hn
    unfold certcheck_mach.path_check.field_words
    have hc : i ≥ Slice.len items := by scalar_tac
    dsimp only
    rw [if_pos hc]
    exact gt_ok (Fr.refl _)
  | succ n ih =>
    intro ar ps items i work want hn
    unfold certcheck_mach.path_check.field_words
    dsimp only
    by_cases hc : i ≥ Slice.len items
    · rw [if_pos hc]
      exact gt_ok (Fr.refl _)
    · rw [if_neg hc]
      unfold FWs at sFW
      have sRec : ∀ (i3 : Usize), i + 1#usize = ok i3 → ∀ (ar : Arena)
          (ps : certcheck_mach.path_check.P) (work : U64) (want : alloc.vec.Vec U32),
          GT ar (certcheck_mach.path_check.field_words ar ps items i3 depth work want)
            (fun x => x.2.1) := by
        intro i3 hi3 ar ps work want
        have e3 := BeamcProofs.Ssa.add1_ok _ _ hi3
        exact ih _ _ _ _ _ _ (by scalar_tac)
      gcrawl

set_option maxHeartbeats 3000000 in
theorem aw_of {depth : U32} (sFW : FWs depth) (sFWS : FWSs depth) : AWs depth := by
  unfold FWs at sFW
  unfold FWSs at sFWS
  have sp1 := @gt_awl0
  have sp2 := @gt_awl1
  intro ar ps v work
  unfold certcheck_mach.path_check.alloc_word
  by_cases h1 : depth > 8#u32
  · rw [if_pos h1]; exact gt_ok (Fr.refl _)
  rw [if_neg h1]
  by_cases h2 : ps.heap = ssa_sym.sym.NONE
  · rw [if_pos h2]; exact gt_ok (Fr.refl _)
  rw [if_neg h2]
  by_cases h3 : ps.heap0 = ssa_sym.sym.NONE
  · rw [if_pos h3]; exact gt_ok (Fr.refl _)
  rw [if_neg h3]
  by_cases h4 : ps.room <= 0#i64
  · rw [if_pos h4]; exact gt_ok (Fr.refl _)
  rw [if_neg h4]
  refine gt_bind_pure (fun nd _ => ?_)
  cases nd <;> try exact gt_ok (Fr.refl _)
  try dsimp only
  split
  · refine gt_bind_pure (fun nd2 _ => ?_)
    cases nd2 <;> try exact gt_ok (Fr.refl _)
    try dsimp only
    gcrawl
  · gcrawl

theorem level {depth : U32} (sAWn : ∀ i, depth + 1#u32 = ok i → AWs i) :
    AWs depth ∧ FWs depth ∧ FWSs depth := by
  have sFW := fw_of sAWn
  have sFWS := fws_of sFW
  exact ⟨aw_of sFW sFWS, sFW, sFWS⟩

theorem add1_u32 {k k1 : U32} (h : k + 1#u32 = ok k1) : k1.val = k.val + 1 := by
  have := UScalar.add_equiv k 1#u32
  rw [h] at this; simp at this; simpa using this.2.1

theorem aw_all (k : Nat) : ∀ (depth : U32), 9 - depth.val ≤ k →
    AWs depth ∧ FWs depth ∧ FWSs depth := by
  induction k with
  | zero =>
    intro depth hd
    refine level (fun i hi => aw_big ?_)
    have := add1_u32 hi
    scalar_tac
  | succ k ih =>
    intro depth hd
    refine level (fun i hi => ?_)
    have := add1_u32 hi
    by_cases hb : i > 8#u32
    · exact aw_big hb
    · exact (ih i (by scalar_tac)).1

theorem gt_alloc_word {ar : Arena} {ps : certcheck_mach.path_check.P} {v depth : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.alloc_word ar ps v depth work) (fun x => x.2.1) :=
  (aw_all (9 - depth.val) depth le_rfl).1 ar ps v work

/-! ## Rule 6's pairing -/

theorem gt_vword_at {ar : Arena} {ps : certcheck_mach.path_check.P} {v epoch : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.vword_at ar ps v epoch work) (fun x => x.2.1) := by
  intro r h
  unfold certcheck_mach.path_check.vword_at at h
  obtain ⟨alive, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨w, ar1, work1⟩, hw, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : Fr ar ar1 := gt_wexpand _ hw
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact f1
  · split at h
    · exact f1.trans (gt_alloc_word _ h)
    · cases Result.ok_injective h; exact f1
theorem fr_down {a b : BeamcCore.Opt.ssa_sym.sym.Arena} (h : Fr a b) (nov : b.overflow = false)
    (bd : (absArena b).length < NONE) : a.overflow = false ∧ absArena a <+: absArena b := by
  refine ⟨?_, h.2 nov bd⟩
  cases ha : a.overflow
  · rfl
  · rw [h.1 ha] at nov; cases nov

end BeamcProofs.RouteB.Checker.ExitFrame
