import BeamcProofs.Ssa.VerifyDomUses

open Aeneas Aeneas.Std

namespace BeamcProofs.Ssa
open BeamcCore.Opt

/-- An edge of the segment CFG, represented by the verifier's successor table. -/
def SegmentEdge (g : ssa.verify.SegGraph) (src dst : Nat) : Prop :=
  ∃ (hsrc : src < g.sstart.val.length) (hend : src + 1 < g.sstart.val.length)
    (k : Nat) (hk : k < g.slist.val.length),
    g.sstart.val[src].val ≤ k ∧ k < g.sstart.val[src + 1].val ∧ g.slist.val[k].val = dst

/-- A finite execution path from segment zero, with the most recent segment first. -/
inductive SegmentWalk (g : ssa.verify.SegGraph) : Nat → List Nat → Prop where
  | entry : SegmentWalk g 0 [0]
  | next : SegmentWalk g src path → SegmentEdge g src dst → SegmentWalk g dst (dst :: path)

/-- A segment lies in its own interval and in any strict enclosing DFS interval. -/
def InDomInterval (d : ssa.verify.DomInfo) (owner node : Nat) : Prop :=
  owner = node ∨
    ∃ (hp : owner < d.pre.val.length) (hq : owner < d.post.val.length)
      (hnp : node < d.pre.val.length) (hnq : node < d.post.val.length),
      d.pre.val[owner] ≠ ssa.verify.NONE ∧ d.pre.val[node] ≠ ssa.verify.NONE ∧
      d.pre.val[owner].val < d.pre.val[node].val ∧ d.post.val[node].val < d.post.val[owner].val

def SegmentNumbered (d : ssa.verify.DomInfo) (node : Nat) : Prop :=
  ∃ h : node < d.pre.val.length, d.pre.val[node] ≠ ssa.verify.NONE

/-- A numbered predecessor of any strict member of a dominance interval belongs to it. -/
structure DomIntervalsClosed (g : ssa.verify.SegGraph) (d : ssa.verify.DomInfo) : Prop where
  entry_numbered : SegmentNumbered d 0
  edge_numbered : ∀ {src dst}, SegmentEdge g src dst → SegmentNumbered d src → SegmentNumbered d dst
  entry : ∀ owner, InDomInterval d owner 0 → owner = 0
  predecessor : ∀ {src dst owner}, SegmentEdge g src dst → SegmentNumbered d src →
    owner ≠ dst → InDomInterval d owner dst → InDomInterval d owner src

theorem numbered_on_path {g : ssa.verify.SegGraph} {d : ssa.verify.DomInfo}
    (h : DomIntervalsClosed g d) {node : Nat} {path : List Nat} (hw : SegmentWalk g node path) :
    SegmentNumbered d node := by
  induction hw with
  | entry => exact h.entry_numbered
  | next _ hedge ih => exact h.edge_numbered hedge ih

theorem interval_dominates_path {g : ssa.verify.SegGraph} {d : ssa.verify.DomInfo}
    (h : DomIntervalsClosed g d) {owner node : Nat} {path : List Nat}
    (hpath : SegmentWalk g node path) (hin : InDomInterval d owner node) : owner ∈ path := by
  induction hpath with
  | entry => simp [h.entry owner hin]
  | @next src path dst hp hedge ih =>
    by_cases heq : owner = dst
    · simp [heq]
    · exact List.mem_cons_of_mem dst (ih (h.predecessor hedge (numbered_on_path h hp) heq hin))

/-- The checked definition segment has already been visited on every path to the use.
For a local definition the position check gives strict order within that segment. -/
theorem checked_use_precedes_path {g : ssa.verify.SegGraph} {d : ssa.verify.DomInfo}
    {v : ssa.ValId} {node : Std.U32} {pos : Std.I64}
    (hclosed : DomIntervalsClosed g d) (huse : CheckedUse d v node pos) :
    ∃ hv : v.val < d.def_node.val.length,
      let dn := d.def_node.val[v.val]
      (∀ path, SegmentWalk g node.val path → dn.val ∈ path) ∧
      (dn = node → ∃ hp : v.val < d.def_pos.val.length, d.def_pos.val[v.val].val < pos.val) := by
  obtain ⟨hv, _, hlocal | hcross⟩ := huse
  · obtain ⟨heq, hpos⟩ := hlocal
    refine ⟨hv, fun path hpath => ?_, fun _ => hpos⟩
    exact interval_dominates_path hclosed hpath (Or.inl (congrArg UScalar.val heq))
  · obtain ⟨hne, hp, hq, hnp, hnq, hd, hn, hpre, hpost⟩ := hcross
    refine ⟨hv, fun path hpath => ?_, fun heq => (hne heq).elim⟩
    exact interval_dominates_path hclosed hpath (Or.inr ⟨hp, hq, hnp, hnq, hd, hn, hpre, hpost⟩)

end BeamcProofs.Ssa
