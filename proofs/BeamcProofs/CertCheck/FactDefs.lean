import BeamcProofs.CertCheck.Coh
import BeamcProofs.CertCheck.AddSound
import BeamcProofs.Sim.FullRepr

/-!
# What a tag or size fact says of a value (BRANCH-FACTS, TAG-VAL, SIZE-VAL; LV)

A branch records a tag fact `(t, k)` ("node `t`'s word has primary tag `k`") or a size fact `(t, n)` ("node `t` is a
tuple of `n` words"). Both hold of the value the node's word represents, so they stay true when a collection moves the
object: `ObjFacts`. `NodeFacts` says so of every value node of the `Term` lane, and that the facts name nodes the arena
has (so a node a barrier adds has none). Only a branch adds facts; every other step keeps or drops them (`FactsKept`).
`ptag` stays in `HeapZoneOf`'s namespace; it is here so the walk's invariant can name it.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.HeapZoneOf

open BeamcProofs.Spec
open BeamcProofs.Sim

/-- The primary tag every representation of a value has. -/
noncomputable def ptag : FullVal → Nat
  | .int n => open Classical in if IsFixnum n then 3 else 2
  | .cons _ _ => 1
  | .atom _ => 3
  | .nil => 3
  | .pid i => if i.node = 0 then 3 else 2
  | .port i => if i.node = 0 then 3 else 2
  | _ => 2

end BeamcProofs.CertCheck.HeapZoneOf

namespace BeamcProofs.CertCheck.FactDefs

open BeamcCore.CertCheck
open BeamcProofs.Spec (FullVal)
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.CertCheck.HeapZoneOf (ptag)

/-- The tag and size facts `st` has on node `t` are true of the value `x`. -/
def ObjFacts (st : certcheck_mach.MState) (t : Std.U32) (x : FullVal) : Prop :=
  (∀ e ∈ st.tags.val, e.1 = t → ptag x = e.2.val) ∧
    ∀ e ∈ st.sizes.val, e.1 = t → ∃ es, x = .tuple es ∧ e.2.val ≤ es.length + 1

/-- `st'` has no tag or size fact `st` has not. -/
def FactsKept (st st' : certcheck_mach.MState) : Prop :=
  (∀ e ∈ st'.tags.val, e ∈ st.tags.val) ∧ ∀ e ∈ st'.sizes.val, e ∈ st.sizes.val

theorem FactsKept.of_eq {st st' : certcheck_mach.MState} (h : st'.tags = st.tags ∧ st'.sizes = st.sizes) :
    FactsKept st st' :=
  ⟨fun e he => by rw [← h.1]; exact he, fun e he => by rw [← h.2]; exact he⟩

theorem FactsKept.trans {a b c : certcheck_mach.MState} (h1 : FactsKept a b) (h2 : FactsKept b c) : FactsKept a c :=
  ⟨fun e he => h1.1 e (h2.1 e he), fun e he => h1.2 e (h2.2 e he)⟩

theorem ObjFacts.keep {st st' : certcheck_mach.MState} {t : Std.U32} {x : FullVal} (h : ObjFacts st t x)
    (k : FactsKept st st') : ObjFacts st' t x :=
  ⟨fun e he => h.1 e (k.1 e he), fun e he => h.2 e (k.2 e he)⟩

/-- **The facts of `st` are true at the value map `vn`**: each names a node of `ar`, and on a value node of the `Term`
lane it holds of the node's value. (`branch_facts` does not look at the lane.) -/
structure NodeFacts (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) : Prop where
  tagsIn : ∀ e ∈ st.tags.val, e.1.val < ar.nodes.val.length
  sizesIn : ∀ e ∈ st.sizes.val, e.1.val < ar.nodes.val.length
  sizesPos : ∀ e ∈ st.sizes.val, 1#i64 ≤ e.2
  val : ∀ (t : Std.U32) v, ((wArena ar)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
    vn t.val = some (.Term, v) → ObjFacts st t v

/-- A state without facts. -/
theorem NodeFacts.nil {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} (ht : st.tags.val = []) (hz : st.sizes.val = []) :
    NodeFacts ar st vn := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun t v _ _ => ⟨fun e he => ?_, fun e he => ?_⟩⟩ <;>
    first
      | (rw [ht] at he; cases he)
      | (rw [hz] at he; cases he)

/-- A move that adds no fact, over a growing arena. -/
theorem NodeFacts.keep {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {st st' : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} (h : NodeFacts ar st vn) (k : FactsKept st st')
    (pre : ar.nodes.val <+: ar'.nodes.val) : NodeFacts ar' st' vn := by
  have old : ∀ x : Nat, x < ar.nodes.val.length →
      ((wArena ar')[x]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ((wArena ar)[x]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
    intro x hx hv
    have hl : x < (wArena ar).length := by simpa [wArena] using hx
    rwa [BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.CertCheck.Coh.wArena_prefix pre)
      (List.getElem?_eq_getElem hl), ← List.getElem?_eq_getElem hl] at hv
  refine ⟨fun e he => lt_of_lt_of_le (h.tagsIn e (k.1 e he)) pre.length_le,
    fun e he => lt_of_lt_of_le (h.sizesIn e (k.2 e he)) pre.length_le,
    fun e he => h.sizesPos e (k.2 e he), fun t v hv hvn => ⟨?_, ?_⟩⟩
  · rintro e he rfl
    exact (h.val e.1 v (old _ (h.tagsIn e (k.1 e he)) hv) hvn).1 e (k.1 e he) rfl
  · rintro e he rfl
    exact (h.val e.1 v (old _ (h.sizesIn e (k.2 e he)) hv) hvn).2 e (k.2 e he) rfl

/-- No fact names a node the arena does not have yet. -/
theorem NodeFacts.fresh {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} (h : NodeFacts ar st vn) {t : Std.U32}
    (new : ar.nodes.val.length ≤ t.val) (x : FullVal) : ObjFacts st t x := by
  refine ⟨?_, ?_⟩
  · rintro e he rfl; have := h.tagsIn e he; omega
  · rintro e he rfl; have := h.sizesIn e he; omega

/-- The tag facts, as `HeapZoneOf` asks them (`tagV`). -/
theorem NodeFacts.tagV {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} (h : NodeFacts ar st vn) :
    ∀ e ∈ st.tags.val, ((wArena ar)[e.1.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ∀ v, vn e.1.val = some (.Term, v) → ptag v = e.2.val :=
  fun e he hv v hvn => (h.val e.1 v hv hvn).1 e he rfl

/-- The size facts, as `HeapZoneOf` asks them (`sizeV`). -/
theorem NodeFacts.sizeV {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} (h : NodeFacts ar st vn) :
    ∀ e ∈ st.sizes.val, ((wArena ar)[e.1.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
      ∀ v, vn e.1.val = some (.Term, v) → ∃ es, v = .tuple es ∧ e.2.val ≤ es.length + 1 :=
  fun e he hv v hvn => (h.val e.1 v hv hvn).2 e he rfl

end BeamcProofs.CertCheck.FactDefs
