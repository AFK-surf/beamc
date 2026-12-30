import BeamcProofs.SsaSym.Instr

/-!
# Group 0: `instr_sym` keeps the arena well formed

`instr_sym` only appends to the arena, keeps it well formed, and returns symbols inside
it (or `NONE` for effect results), so a client can chain it along a block.
-/

namespace BeamcProofs.SsaSym

open BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (instrOperands)

/-- What a client needs to chain `instr_sym`. -/
def ArenaOk (ar : Arena) (r : Arena × InstrSym) : Prop :=
  ar <+: r.1 ∧ r.1.WF ∧ (∀ d ∈ r.2.defs, d.2 = NONE ∨ d.2 < r.1.length) ∧
    (r.2.fails = NONE ∨ r.2.fails < r.1.length)

theorem arenaOk_other (ar : Arena) (k : Kind) (wf : ar.WF) : ArenaOk ar (ar, .other k) :=
  ⟨List.prefix_refl ar, wf, by simp [InstrSym.other], Or.inl rfl⟩

theorem arenaOk_pureDef {ar : Arena} {n : Node} (dst : ssa.ValId) (wf : ar.WF)
    (below : n.Below ar.length) : ArenaOk ar (pureDef ar dst n) := by
  refine ⟨intern_prefix ar n, intern_wf wf below, ?_, Or.inl rfl⟩
  intro d hd
  simp only [pureDef, List.mem_singleton] at hd
  subst hd
  exact Or.inr (intern_index ar n).1

theorem arenaOk_pair {ar : Arena} {o a b : Nat} (k : Kind) (dst : ssa.ValId)
    (exit : Option ssa.BlockId) (wf : ar.WF) (ha : a < ar.length) (hb : b < ar.length) :
    ArenaOk ar ((((ar.intern (.op o a b)).1.intern (.fails o a b))).1,
      ⟨k, [(dst, (ar.intern (.op o a b)).2)], ((ar.intern (.op o a b)).1.intern (.fails o a b)).2,
        exit⟩) := by
  have pre₁ := intern_prefix ar (.op o a b)
  have wf₁ : (ar.intern (.op o a b)).1.WF := intern_wf wf ⟨ha, Or.inr hb⟩
  have len₁ := pre₁.length_le
  have pre₂ := intern_prefix (ar.intern (.op o a b)).1 (.fails o a b)
  have len₂ := pre₂.length_le
  refine ⟨pre₁.trans pre₂, intern_wf wf₁ ⟨by omega, Or.inr (by omega)⟩, ?_, ?_⟩
  · intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact Or.inr (lt_of_lt_of_le (intern_index ar (.op o a b)).1 len₂)
  · exact Or.inr (intern_index _ _).1

theorem arenaOk_effect (ar : Arena) (dsts : List ssa.ValId) (wf : ar.WF) :
    ArenaOk ar (ar, ⟨.effect, dsts.map (·, NONE), NONE, none⟩) := by
  refine ⟨List.prefix_refl ar, wf, ?_, Or.inl rfl⟩
  intro d hd
  simp only [List.mem_map] at hd
  obtain ⟨_, _, rfl⟩ := hd
  exact Or.inl rfl

theorem arenaOk_of_prefix {ar ar' : Arena} {r : Arena × InstrSym} (pre : ar <+: ar')
    (h : ArenaOk ar' r) : ArenaOk ar r :=
  ⟨pre.trans h.1, h.2⟩

theorem arenaOk_tuple {ar : Arena} (i : Int) (dst : ssa.ValId) {sa : Nat} (wf : ar.WF)
    (ha : sa < ar.length) :
    ArenaOk ar (pureDef (ar.intern (.int i)).1 dst
      (.op OP_TUPLE_GET sa (ar.intern (.int i)).2)) := by
  have pre := intern_prefix ar (.int i)
  have := pre.length_le
  exact arenaOk_of_prefix pre (arenaOk_pureDef _ (intern_wf wf trivial)
    ⟨by omega, Or.inr (intern_index ar _).1⟩)

theorem arg_lt {ar : Arena} {syms : List Nat} {i : Nat} (inArena : ∀ a ∈ syms, a < ar.length)
    (h : i < syms.length) : arg syms i < ar.length := by
  simp only [arg, List.getElem?_eq_getElem h, Option.getD_some]
  exact inArena _ (List.getElem_mem h)

/-- **Group 0.** `instr_sym` only appends to the arena, keeps it well formed, and returns
symbols inside it. -/
theorem instrSym_arena {ar : Arena} {f : ssa.SsaFunction} {ins : ssa.SsaInstr}
    {syms : List Nat} (wf : ar.WF) (inArena : ∀ a ∈ syms, a < ar.length)
    (hlen : syms.length = (instrOperands ins).length) :
    ArenaOk ar (instrSym ar f ins syms) := by
  cases ins
  all_goals simp only [instrOperands, List.length_cons, List.length_nil] at hlen
  all_goals simp only [instrSym]
  all_goals (repeat' split)
  all_goals
    first
    | exact arenaOk_other ar _ wf
    | exact arenaOk_pureDef _ wf trivial
    | exact arenaOk_effect ar _ wf
    | exact arenaOk_pair _ _ _ wf (arg_lt inArena (by omega)) (arg_lt inArena (by omega))
    | exact arenaOk_pureDef _ wf ⟨arg_lt inArena (by omega), Or.inr (arg_lt inArena (by omega))⟩
    | exact arenaOk_pureDef _ wf ⟨arg_lt inArena (by omega), Or.inl rfl⟩
    | exact arenaOk_tuple _ _ wf (arg_lt inArena (by omega))

end BeamcProofs.SsaSym
