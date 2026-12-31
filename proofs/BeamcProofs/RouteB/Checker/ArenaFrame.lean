import BeamcProofs.RouteB.Checker.WexpandRows
import BeamcProofs.RouteB.Checker.RunOk

/-! # The arena frame relation `Fr` / `GT` (B3, for `JUSTIFIES-GROW`)

The prefix of LV's `U1Frame` (int line) that `JustifiesFrame` uses, on the #1663 extraction: `Fr` (sticky
overflow, an accepted later arena extends the earlier one on the mirror), `GT ar m g` (every result of
`m` frames `ar` to `g x`), the bind / loop rules and the arena primitives. `U1Frame`'s rule-6 half
(`pair_barrier`, `exc_decide`) is not here: #1663 has no `exc_decide`.
-/


open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.RouteB.Checker.ArenaFrame

open BeamcCore.CertCheck
open BeamcProofs.SsaSym (NONE)
open BeamcProofs.SsaSym.Ext (absArena)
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


theorem gt_wexpand_from {ar : Arena} {lits : certcheck_word.Lits} {alive : Slice U32}
    {seed : Slice (U32 × U32)} {n ep : U32} {work : U64} :
    GT ar (certcheck_word.wexpand_from ar lits alive seed n ep work) (fun x => x.2.1) := by
  rintro ⟨w, ar', work'⟩ h
  exact Fr.of_grows (BeamcProofs.RouteB.Cut.Wexpand.wexpand_from_grows h)

theorem gt_wexpand {ar : Arena} {lits : certcheck_word.Lits} {alive : Slice U32} {n ep : U32}
    {work : U64} :
    GT ar (certcheck_word.wexpand ar lits alive n ep work) (fun x => x.2.1) := by
  rintro ⟨w, ar', work'⟩ h
  exact Fr.of_grows (wexpandFrameThm ar lits alive n ep work w ar' work' h)


set_option hygiene false in
/-- Take apart the latest bound result `xx` one pair at a time, only when it is a product (an
`Arena`, a scalar or a `Bool` is left alone). -/
elab "gsplitxx" : tactic => Lean.Elab.Tactic.withMainContext do
  let some d := (← Lean.getLCtx).findFromUserName? `xx | throwError "gsplitxx: no xx"
  let t ← Lean.Meta.whnfR (← Lean.instantiateMVars d.type)
  unless t.isAppOfArity ``Prod 2 do throwError "gsplitxx: xx is not a pair"
  Lean.Elab.Tactic.evalTactic (← `(tactic| rcases xx with ⟨_, xx⟩))


end BeamcProofs.RouteB.Checker.ArenaFrame
