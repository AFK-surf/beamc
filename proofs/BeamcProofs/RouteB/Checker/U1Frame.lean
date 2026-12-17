import BeamcProofs.SsaSym.SrcWalk
import BeamcProofs.RouteB.Checker.WexpandRows
import BeamcProofs.RouteB.Checker.RunOk

/-! # U1's arena frame (P1, rule 6; for P2's rule 8 U1 branch, `u1frame`)

A BIF call with an exception edge that the walk decided raised (`TakenExc`) runs
`pair_barrier` (rule 6's pairing: `bar_args_ok` → `arg_word` → `src_val` / `vword_at` →
`wexpand` / `alloc_word`) and then `exc_decide` (`imm`, `intern (SetCC …)`, `justifies`).
**Every one of them only appends to the arena** (`u1frame_of`): an accepted end arena (no
overflow, below `NONE`) extends, on the mirror, the arena the row started from.

Only the prefix half is proved here. Well-formedness of the end arena is not carried per step:
it comes from the final arena's `arena_facts_ok` (RULES §238; `wf_of_prefix`), as LV's `faEnd`
(P2 / P1 12-16 02:16).

The frame relation is `Fr`: overflow is sticky, and an accepted later arena extends the earlier
one. `src_val` gives exactly that (`src_val_ov`, `src_val_prefix`); every other step gives the
stronger `Grows` (raw node prefix, sticky overflow). `GT ar m g` says every result of `m`
frames `ar` to `g x`; `gcrawl` walks an extracted body bind by bind.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.U1Frame

open BeamcCore.CertCheck
open BeamcProofs.SsaSym (NONE)
open BeamcProofs.SsaSym.Ext (absArena iteB_t iteB_f iteP_t iteP_f src_val_ov src_val_prefix)
open BeamcProofs.RouteB.Cut.Wexpand (Grows imm_grows' intern_grows add_grows wexpandFrameThm)

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## The frame relation -/

/-- `b` frames `a`: sticky overflow, and an accepted `b` extends `a` on the mirror. -/
def Fr (a b : Arena) : Prop :=
  (a.overflow = true → b.overflow = true) ∧
  (b.overflow = false → (absArena b).length < NONE → absArena a <+: absArena b)

theorem Fr.refl (a : Arena) : Fr a a := ⟨id, fun _ _ => List.prefix_refl _⟩

theorem Fr.trans {a b c : Arena} (h1 : Fr a b) (h2 : Fr b c) : Fr a c := by
  refine ⟨fun o => h2.1 (h1.1 o), fun nc bc => ?_⟩
  have nb : b.overflow = false := by
    cases hb : b.overflow
    · rfl
    · rw [h2.1 hb] at nc; cases nc
  have pbc := h2.2 nc bc
  exact (h1.2 nb (Nat.lt_of_le_of_lt pbc.length_le bc)).trans pbc

theorem Fr.of_grows {a b : Arena} (g : Grows a b) : Fr a b := by
  refine ⟨g.2, fun _ _ => ?_⟩
  obtain ⟨t, ht⟩ := g.1
  exact ⟨t.map BeamcProofs.SsaSym.Ext.absNode, by simp [absArena, ← ht]⟩

/-! ## Frames of monadic code -/

/-- Every result `x` of `m` frames `ar` to `g x`. -/
def GT {α : Type} (ar : Arena) (m : Result α) (g : α → Arena) : Prop :=
  ∀ x, m = ok x → Fr ar (g x)

theorem gt_ok {α : Type} {ar : Arena} {a : α} {g : α → Arena} (h : Fr ar (g a)) :
    GT ar (ok a) g := by
  intro x hx; cases Result.ok_injective hx; exact h

theorem gt_bind {α β : Type} {ar : Arena} {m : Result α} {k : α → Result β} {g1 : α → Arena}
    {g2 : β → Arena} (hm : GT ar m g1) (hk : ∀ x, m = ok x → GT (g1 x) (k x) g2) :
    GT ar (Std.bind m k) g2 := by
  intro y hy
  obtain ⟨x, hx, hy⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hy
  exact (hm x hx).trans (hk x hx y hy)

/-- A bind whose first part does not return an arena. -/
theorem gt_bind_pure {α β : Type} {ar : Arena} {m : Result α} {k : α → Result β}
    {g2 : β → Arena} (hk : ∀ x, m = ok x → GT ar (k x) g2) : GT ar (Std.bind m k) g2 :=
  gt_bind (g1 := fun _ => ar) (fun _ _ => Fr.refl ar) hk

/-- Binds whose first part is compound code returning an arena in a known position. -/
theorem gt_bind_fst {γ β : Type} {ar : Arena} {m : Result (Arena × γ)} {k : Arena × γ → Result β}
    {g2 : β → Arena} (hm : GT ar m (fun x => x.1)) (hk : ∀ x, m = ok x → GT x.1 (k x) g2) :
    GT ar (Std.bind m k) g2 := gt_bind hm hk

theorem gt_bind_snd {γ β : Type} {ar : Arena} {m : Result (γ × Arena)} {k : γ × Arena → Result β}
    {g2 : β → Arena} (hm : GT ar m (fun x => x.2)) (hk : ∀ x, m = ok x → GT x.2 (k x) g2) :
    GT ar (Std.bind m k) g2 := gt_bind hm hk

theorem gt_bind_snd1 {γ δ β : Type} {ar : Arena} {m : Result (γ × Arena × δ)}
    {k : γ × Arena × δ → Result β} {g2 : β → Arena} (hm : GT ar m (fun x => x.2.1))
    (hk : ∀ x, m = ok x → GT x.2.1 (k x) g2) : GT ar (Std.bind m k) g2 := gt_bind hm hk

theorem gt_loop {α β : Type} (body : α → Result (ControlFlow α β)) (ga : α → Arena)
    (gb : β → Arena)
    (hb : ∀ x, GT (ga x) (body x) (fun r => match r with | cont x' => ga x' | done y => gb y))
    (x : α) : GT (ga x) (loop body x) gb := by
  have := BeamcProofs.Opt.Escape.loop_success body (fun x' => Fr (ga x) (ga x'))
    (fun y => Fr (ga x) (gb y)) (fun x1 x2 i s => i.trans (hb x1 _ s))
    (fun x1 y i s => i.trans (hb x1 _ s))
  exact fun y hy => this x y (Fr.refl _) hy

/-! ## The arena primitives -/

theorem gt_imm {ar : Arena} {c : U64} : GT ar (ssa_sym.sym.Arena.imm ar c) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h; exact Fr.of_grows (imm_grows' h)

theorem gt_intern {ar : Arena} {n : BeamcCore.Opt.ssa_sym.sym.Node} :
    GT ar (ssa_sym.sym.Arena.intern ar n) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h; exact Fr.of_grows (intern_grows h)

theorem gt_add {ar : Arena} {a b : U32} {neg : Bool} :
    GT ar (ssa_sym.sym.Arena.add ar a b neg) (fun x => x.2) := by
  rintro ⟨_, ar'⟩ h; exact Fr.of_grows (add_grows h)

theorem gt_wexpand {ar : Arena} {lits : certcheck_word.Lits} {alive : Slice U32} {n ep : U32}
    {work : U64} :
    GT ar (certcheck_word.wexpand ar lits alive n ep work) (fun x => x.2.1) := by
  rintro ⟨w, ar', work'⟩ h
  exact Fr.of_grows (wexpandFrameThm ar lits alive n ep work w ar' work' h)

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

set_option maxHeartbeats 1600000 in
theorem gt_awl0 {ar : Arena} {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec Bool}
    {l : certcheck_word.Lits} {v2 : alloc.vec.Vec (U32 × U32 × Bool × U32)}
    {v3 : alloc.vec.Vec certcheck_mach.path_check.Bar} {i i1 i2 : Usize} {i3 i4 : U32}
    {v4 : alloc.vec.Vec (U32 × U32 × Usize)} {v5 : alloc.vec.Vec (U32 × U8 × U32)} {i5 i6 : U32} {i7 : I64}
    {v6 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)} {v7 : alloc.vec.Vec (U32 × Bool)}
    {v8 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)} {i8 : U32}
    {work : U64} {want : alloc.vec.Vec U32}
    {size : I64} {found : U32} {c : Usize} :
    GT ar (certcheck_mach.path_check.alloc_word_loop0 ar v v1 l v2 v3 i i1 i2 i3 i4 v4 v5 i5 i6 i7 v6
      v7 v8 i8 work want size found c) (fun x => x.1) := by
  unfold certcheck_mach.path_check.alloc_word_loop0
  have sp1 := @gt_alloc_at
  refine gt_loop (ga := fun (x : Arena × U64 × U32 × Usize) => x.1)
    (gb := fun (y : Arena × U64 × U32) => y.1) _ ?_ (ar, work, found, c)
  rintro ⟨ar1, work1, found1, c1⟩
  dsimp only
  unfold certcheck_mach.path_check.alloc_word_loop0.body
  gcrawl

set_option maxHeartbeats 1600000 in
theorem gt_awl1 {ar : Arena} {v : alloc.vec.Vec U32} {v1 : alloc.vec.Vec Bool}
    {l : certcheck_word.Lits} {v2 : alloc.vec.Vec (U32 × U32 × Bool × U32)}
    {v3 : alloc.vec.Vec certcheck_mach.path_check.Bar} {i i1 i2 : Usize} {i3 i4 : U32}
    {v4 : alloc.vec.Vec (U32 × U32 × Usize)} {v5 : alloc.vec.Vec (U32 × U8 × U32)} {i5 i6 : U32} {i7 : I64}
    {v6 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)} {v7 : alloc.vec.Vec (U32 × Bool)}
    {v8 : alloc.vec.Vec (U32 × alloc.vec.Vec U32)} {i8 : U32}
    {work : U64} {want : alloc.vec.Vec U32}
    {size : I64} {found : U32} {c : Usize} :
    GT ar (certcheck_mach.path_check.alloc_word_loop1 ar v v1 l v2 v3 i i1 i2 i3 i4 v4 v5 i5 i6 i7 v6
      v7 v8 i8 work want size found c) (fun x => x.1) := by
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

set_option maxHeartbeats 4000000 in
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
  by_cases h4 : ps.room ≤ 0#i64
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

theorem gt_arg_word {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {u epoch : U32} {work : U64} :
    GT ar (certcheck_mach.path_check.arg_word ar f ps u epoch work) (fun x => x.2.1) := by
  intro r h
  unfold certcheck_mach.path_check.arg_word at h
  obtain ⟨⟨v, ar1⟩, hv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : Fr ar ar1 := gt_src_val _ hv
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact f1
  · exact f1.trans (gt_vword_at _ h)

theorem gt_bar_args_ok {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {vs : Slice BeamcCore.Opt.ssa.ValId} {work : U64} :
    GT ar (certcheck_mach.path_check.bar_args_ok ar f ps vs work) (fun x => x.2.1) := by
  unfold certcheck_mach.path_check.bar_args_ok
  refine gt_bind_pure (fun b _ => ?_)
  refine gt_bind_pure (fun sm _ => ?_)
  refine gt_bind_pure (fun vm _ => ?_)
  refine gt_bind (g1 := fun (y : Arena × U64 × Bool) => y.1) ?_ (fun xx _ => ?_)
  swap
  · try simp only [uncurry_apply_pair]
    exact gt_ok (Fr.refl _)
  unfold certcheck_mach.path_check.bar_args_ok_loop
  have sp1 := @gt_arg_word
  refine gt_loop (ga := fun (x : Arena × U64 × Bool × Usize) => x.1)
    (gb := fun (y : Arena × U64 × Bool) => y.1) _ ?_ (ar, work, true, 0#usize)
  rintro ⟨ar1, work1, ok1, i7⟩
  dsimp only
  unfold certcheck_mach.path_check.bar_args_ok_loop.body
  gcrawl

theorem gt_pair_barrier {ar : Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {px : certfmt.PathExt} {ps : certcheck_mach.path_check.P}
    {key : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {work : U64} :
    GT ar (certcheck_mach.path_check.pair_barrier ar f px ps key work) (fun x => x.2.1) := by
  obtain ⟨kop, kimm, kvs⟩ := key
  intro r h
  unfold certcheck_mach.path_check.pair_barrier at h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact Fr.refl _
  split at h
  · cases Result.ok_injective h; exact Fr.refl _
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact Fr.refl _
  split at h
  · cases Result.ok_injective h; exact Fr.refl _
  split at h
  · cases Result.ok_injective h; exact Fr.refl _
  obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h; exact Fr.refl _
  try simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h; exact Fr.refl _
  obtain ⟨⟨b1, ar1, psB, work1⟩, hb, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have f1 : Fr ar ar1 := gt_bar_args_ok _ hb
  try simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨res, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i5, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i6, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h; exact f1
  · cases Result.ok_injective h; exact f1

/-! ## The exception check -/

/-- `exc_decide` deciding `raised` on a taken row: an `imm` and an `intern` grow the arena to
`arm` (not overflowed), the next decision `d` justifies the check node, and the walk state is
the one after the decision cursor. -/
theorem exc_decide_raised {ar ar' : Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : certfmt.PathExt} {res : Slice U32} {handler : U32} {w w' : U64}
    (h : certcheck_mach.path_check.exc_decide ar ps px res handler true w =
      ok (certcheck_mach.path_check.EXC_RAISED, ar', ps', w')) :
    ∃ (arm : Arena) (d : certfmt.Decision) (node : U32),
      Grows ar arm ∧ arm.overflow = false ∧
      certcheck_mach.path_check.next_dec ps px = ok (some d, ps') ∧
      certcheck_mach.path_check.justifies arm ps' px d node true w = ok (true, ar', w') ∧
      ar'.overflow = false := by
  have ne : ∀ {c : U8} {a : Arena} {q : certcheck_mach.path_check.P} {d : U64},
      c ≠ certcheck_mach.path_check.EXC_RAISED →
      (ok (c, a, q, d) : Result (U8 × Arena × certcheck_mach.path_check.P × U64)) ≠
        ok (certcheck_mach.path_check.EXC_RAISED, ar', ps', w') := by
    intro c a q d hc e
    have e := Result.ok_injective e
    simp only [Prod.mk.injEq] at e
    exact hc e.1
  have nV : opt_verify.VALID ≠ certcheck_mach.path_check.EXC_RAISED := by
    unfold opt_verify.VALID certcheck_mach.path_check.EXC_RAISED; decide
  have nS : certcheck.CC_SYNC ≠ certcheck_mach.path_check.EXC_RAISED := by
    unfold certcheck.CC_SYNC certcheck_mach.path_check.EXC_RAISED; decide
  have nD : certcheck.CC_DECIDE ≠ certcheck_mach.path_check.EXC_RAISED := by
    unfold certcheck.CC_DECIDE certcheck_mach.path_check.EXC_RAISED; decide
  have nR : opt_verify.REJECT_SIZE ≠ certcheck_mach.path_check.EXC_RAISED := by
    unfold opt_verify.REJECT_SIZE certcheck_mach.path_check.EXC_RAISED; decide
  unfold certcheck_mach.path_check.exc_decide at h
  by_cases c0 : handler = ssa_sym.sym.NONE
  · exact absurd (iteP_t c0 h) (ne nV)
  replace h := iteP_f c0 h
  cases c1 : (Slice.len res != 1#usize)
  · replace h := iteB_f c1 h
    obtain ⟨⟨nv, ar1⟩, hnv, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i1, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨i2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨⟨raised, ar2⟩, hr, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases c2 : ar2.overflow
    · replace h := iteB_f c2 h
      obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      rcases o with _ | x
      · exact absurd h (ne nD)
      -- U1 narrowing (`is_from_tgt_word`): a decision not taken from a target word refuses.
      obtain ⟨b, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases cb : b
      · exact absurd (iteB_f cb h) (ne nD)
      replace h := iteB_t cb h
      obtain ⟨⟨j, ar3, w1⟩, hj, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
      cases c3 : ar3.overflow
      · replace h := iteB_f c3 h
        cases cj : j
        · exact absurd (iteB_f cj h) (ne nD)
        · replace h := iteB_t cj h
          replace h := iteB_t rfl h
          have e := Result.ok_injective h
          simp only [Prod.mk.injEq] at e
          obtain ⟨-, rfl, rfl, rfl⟩ := e
          subst cj
          exact ⟨ar2, x, raised, (imm_grows' hnv).trans (intern_grows hr), c2, hnd, hj, c3⟩
      · exact absurd (iteB_t c3 h) (ne nR)
    · exact absurd (iteB_t c2 h) (ne nR)
  · exact absurd (iteB_t c1 h) (ne nS)

/-- `exc_decide` deciding `raised`: the arena only grew, given `justifies`' frame (B3's `jframe`,
its prefix half). -/
theorem exc_decide_frame {ar ar' : Arena} {ps ps' : certcheck_mach.path_check.P}
    {px : certfmt.PathExt} {res : Slice U32} {handler : U32} {w w' : U64}
    (h : certcheck_mach.path_check.exc_decide ar ps px res handler true w =
      ok (certcheck_mach.path_check.EXC_RAISED, ar', ps', w'))
    (bound : (absArena ar').length < NONE)
    (jpre : ∀ (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE → absArena ar <+: absArena ar') :
    ar.overflow = false ∧ absArena ar <+: absArena ar' := by
  obtain ⟨arm, d, node, g, novm, -, hj, nov'⟩ := exc_decide_raised h
  have pj := jpre _ _ _ _ _ _ _ _ _ hj nov' bound
  refine ⟨?_, ((Fr.of_grows g).2 novm (Nat.lt_of_le_of_lt pj.length_le bound)).trans pj⟩
  cases ho : ar.overflow
  · rfl
  · rw [g.2 ho] at novm; cases novm

/-- **`u1frame`** (P2's rule 8 U1 premise, prefix half): the pairing and the exception check of
a taken BIF call only append to the arena. -/
theorem u1frame_of {f : BeamcCore.Opt.ssa.SsaFunction} {px : certfmt.PathExt}
    {ps ps1 ps' : certcheck_mach.path_check.P}
    {key : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {w w1 w' : U64}
    {ar2 ar3 ar' : Arena} {r : alloc.vec.Vec U32} {t : U32}
    (hp : certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1))
    (hex : certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
      ok (certcheck_mach.path_check.EXC_RAISED, ar', ps', w'))
    (bound : (absArena ar').length + 4 < NONE)
    (jpre : ∀ (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE → absArena ar <+: absArena ar') :
    absArena ar2 <+: absArena ar' := by
  obtain ⟨nov3, p3⟩ := exc_decide_frame hex (by omega) jpre
  have bd3 : (absArena ar3).length < NONE := Nat.lt_of_le_of_lt p3.length_le (by omega)
  exact ((gt_pair_barrier _ hp).2 nov3 bd3).trans p3

/-! ## `Ok` across the pairing and the check (`ok_src_taken`'s `u1`) -/

/-- A prefix of a well-formed arena is well formed. -/
theorem wf_pre {pre ar : BeamcProofs.SsaSym.Arena} (h : pre <+: ar) (wf : ar.WF) : pre.WF := by
  intro j o a b hj
  have hlt : j < pre.length := by
    rcases hj with hj | hj <;> exact (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨t, rfl⟩ := h
  apply wf j o a b
  rw [List.getElem?_append_left hlt]
  exact hj

/-- **B3's `Ok.growWords`** (RULES §238), as used here: an append-only growth of the arena by
the walk's own interns keeps `Ok` when the grown arena is accepted (no overflow, below `NONE`)
and well formed (the final arena's `arena_facts_ok`). -/
def GrowOk (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) : Prop :=
  ∀ (a a' : Arena) (q : certcheck_mach.path_check.P), BeamcProofs.RouteB.Cut.Word.Ok f V a q →
    absArena a <+: absArena a' → a'.overflow = false → (absArena a').WF →
    (absArena a').length < NONE → BeamcProofs.RouteB.Cut.Word.Ok f V a' q

/-- **`ok_src_taken`'s `u1`** (P2's shape, 12-16 02:27): `Ok` on the arena before the pairing
carries to the arena and walk state after the exception check decided `raised`. -/
theorem ok_pair_exc {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {px : certfmt.PathExt} {ps ps1 ps' : certcheck_mach.path_check.P}
    {key : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {w w1 w' : U64}
    {ar2 ar3 ar' : Arena} {r : alloc.vec.Vec U32} {t : U32}
    (ok2 : BeamcProofs.RouteB.Cut.Word.Ok f V ar2 ps)
    (hp : certcheck_mach.path_check.pair_barrier ar2 f px ps key w = ok (some r, ar3, ps1, w1))
    (hex : certcheck_mach.path_check.exc_decide ar3 ps1 px r.deref t true w1 =
      ok (certcheck_mach.path_check.EXC_RAISED, ar', ps', w'))
    (bound : (absArena ar').length + 4 < NONE) (wfEnd : (absArena ar').WF)
    (grow : GrowOk f V)
    (jpre : ∀ (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → (absArena ar').length < NONE → absArena ar <+: absArena ar')
    (justOk : ∀ (ar : Arena) ps px d (node : U32) (holds : Bool) w ar' w',
      certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
      ar'.overflow = false → BeamcProofs.RouteB.Cut.Word.Ok f V ar ps →
      BeamcProofs.RouteB.Cut.Word.Ok f V ar' ps) :
    BeamcProofs.RouteB.Cut.Word.Ok f V ar' ps' := by
  obtain ⟨arm, d, node, g, novm, hnd, hj, nov'⟩ := exc_decide_raised hex
  have pj := jpre _ _ _ _ _ _ _ _ _ hj nov' (by omega)
  have bdm : (absArena arm).length < NONE := Nat.lt_of_le_of_lt pj.length_le (by omega)
  have p3m : absArena ar3 <+: absArena arm := (Fr.of_grows g).2 novm bdm
  have nov3 : ar3.overflow = false := by
    cases ho : ar3.overflow
    · rfl
    · rw [g.2 ho] at novm; cases novm
  have p23 := (gt_pair_barrier _ hp).2 nov3 (Nat.lt_of_le_of_lt p3m.length_le bdm)
  have okm := grow _ _ _ ok2 (p23.trans p3m) novm (wf_pre pj wfEnd) bdm
  obtain ⟨nb, np, rfl⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_shape hp
  obtain ⟨n, rfl⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
  exact justOk _ _ _ _ _ _ _ _ _ hj nov' (BeamcProofs.RouteB.Cut.Word.Ok.lits rfl rfl okm)

end BeamcProofs.RouteB.Checker.U1Frame
