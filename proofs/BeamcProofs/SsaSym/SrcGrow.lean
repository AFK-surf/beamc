import BeamcProofs.SsaSym.Extracted

/-! # How the src walk grows the arena (rule 8, for `OkStep`)

The src half of `OkStep` (P2, 12-15; B3's `Ok`, `RouteB/Checker/RunOk.lean`) needs two facts of a
`Next` row's arena growth, at the extracted level (`wArena` reads extracted nodes):

* the old nodes stay: `absNode` is injective (machine-word nodes carry their extracted node,
  `Node.word n`), so the abstract prefixes the walk lemmas prove are extracted prefixes
  (`ext_prefix`);
* every node the src side adds is a value node (`NewSrc`): constants, `Val`, `Op`, `Fails`, never a
  machine-word or `Fresh` node.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.SsaSym.Ext

open BeamcCore.Opt
open BeamcProofs.SsaSym

/-! ## `absNode` is injective -/

theorem absNode_inj {a b : ssa_sym.sym.Node} (h : absNode a = absNode b) : a = b := by
  cases a <;> cases b <;> simp only [absNode] at h <;> (repeat' (split at h)) <;>
    (try simp only [Node.val.injEq, Node.int.injEq, Node.atomC.injEq, Node.floatC.injEq,
      Node.litC.injEq, Node.i64C.injEq, Node.boolC.injEq, Node.f64C.injEq, Node.op.injEq,
      Node.fails.injEq, Node.fresh.injEq, Node.word.injEq, reduceCtorEq] at h) <;>
    (try exact h) <;>
    (try simp only [ssa_sym.sym.Node.Val.injEq, ssa_sym.sym.Node.Int.injEq,
      ssa_sym.sym.Node.AtomC.injEq, ssa_sym.sym.Node.FloatC.injEq, ssa_sym.sym.Node.LitC.injEq,
      ssa_sym.sym.Node.I64C.injEq, ssa_sym.sym.Node.BoolC.injEq, ssa_sym.sym.Node.F64C.injEq,
      ssa_sym.sym.Node.Op.injEq, ssa_sym.sym.Node.Fails.injEq, ssa_sym.sym.Node.Fresh.injEq]) <;>
    (try casesm* _ ∧ _) <;> (try and_intros) <;>
    first
    | rfl
    | assumption
    | exact UScalar.eq_of_val_eq (by omega)
    | exact IScalar.eq_of_val_eq (by omega)
    | omega
    | simp_all

theorem prefix_of_map_inj {α β : Type _} {g : α → β} (hg : ∀ {a b}, g a = g b → a = b)
    {l l' : List α} (h : l.map g <+: l'.map g) : l <+: l' := by
  rw [List.prefix_iff_eq_take] at h ⊢
  apply List.map_injective_iff.mpr (fun a b e => hg e)
  rw [List.map_take]
  simpa using h

/-- An abstract prefix is an extracted prefix. -/
theorem ext_prefix {ar ar' : ssa_sym.sym.Arena} (h : absArena ar <+: absArena ar') :
    ar.nodes.val <+: ar'.nodes.val :=
  prefix_of_map_inj absNode_inj h

/-! ## The src side adds value nodes only -/

/-- An abstract node the src side may add: not a machine word, not `Fresh`. -/
def SrcNode : Node → Prop
  | .word _ | .fresh _ => False
  | _ => True

/-- Every node of `A'` past `A` is a `SrcNode`. -/
def NewSrc (A A' : Arena) : Prop :=
  ∀ j n, A.length ≤ j → A'[j]? = some n → SrcNode n

theorem NewSrc.refl (A : Arena) : NewSrc A A :=
  fun j _ hj e => absurd e (by rw [List.getElem?_eq_none hj]; simp)

theorem NewSrc.trans {A B C : Arena} (pBC : B <+: C) (h1 : NewSrc A B) (h2 : NewSrc B C) :
    NewSrc A C := by
  intro j n hj e
  by_cases hb : j < B.length
  · obtain ⟨t, rfl⟩ := pBC
    rw [List.getElem?_append_left hb] at e
    exact h1 j n hj e
  · exact h2 j n (by omega) e

theorem InternR.newSrc {A A' : Arena} {n : Node} {i : Nat} (h : InternR A n A' i)
    (hn : SrcNode n) : NewSrc A A' := by
  rcases h.shape with rfl | rfl
  · exact NewSrc.refl _
  · intro j m hj e
    rw [List.getElem?_append_right hj] at e
    rcases (by omega : j - A.length = 0 ∨ 0 < j - A.length) with h0 | h0
    · rw [h0] at e; simp at e; rw [← e]; exact hn
    · simp [List.getElem?_eq_none (by simp; omega : [n].length ≤ j - A.length)] at e

/-- Every leaf of the tree is a `SrcNode`. -/
def STree.LeavesSrc : STree → Prop
  | .leaf n => SrcNode n
  | .op _ a b | .fails _ a b => a.LeavesSrc ∧ b.LeavesSrc
  | _ => True

theorem realized_newSrc {A A' : Arena} {t : STree} {i : Nat} (h : Realized A t A' i) :
    t.LeavesSrc → NewSrc A A' := by
  induction h with
  | sym => exact fun _ => NewSrc.refl _
  | absent => exact fun _ => NewSrc.refl _
  | leaf r => exact fun hl => r.newSrc hl
  | op h1 h2 r ih1 ih2 =>
    intro hl
    exact NewSrc.trans r.pre (NewSrc.trans (realized_prefix h2) (ih1 hl.1) (ih2 hl.2))
      (r.newSrc trivial)
  | fails h1 h2 r ih1 ih2 =>
    intro hl
    exact NewSrc.trans r.pre (NewSrc.trans (realized_prefix h2) (ih1 hl.1) (ih2 hl.2))
      (r.newSrc trivial)
  | opSwap h1 h2 r ih1 ih2 =>
    intro hl
    exact NewSrc.trans r.pre (NewSrc.trans (realized_prefix h2) (ih1 hl.2) (ih2 hl.1))
      (r.newSrc trivial)

end BeamcProofs.SsaSym.Ext
