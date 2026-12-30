import BeamcProofs.CertCheck.Collect
import BeamcProofs.CertCheck.EvalStable

/-!
# Stack-address trees (`SpTerm`, P3 12-20)

A node whose every reachable node is `SpEntry`, `Imm`, `Add` or `Sub`: what `segprod`'s
`sp_node` and `csr_home_nodes` build for frame slot addresses. Such a node is GC-stable
(`spTerm_stable`) and reaches no value node (`spTerm_noVal`); it stays one in a longer arena
(`SpTerm.up`). Used by `HomesSp` (CSR homes) and `AddrTree` (root slots, `addr_tree`).
-/

namespace BeamcProofs.CertCheck.HomesSp

open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Live
open BeamcProofs.CertCheck.EvalStable (kidsW)
open BeamcProofs.CertCheck.Collect (Stable isCsr epOK isReadLeaf)

/-- The nodes of a stack address: `SpEntry`, `Imm`, `Add`, `Sub`. -/
def SpAddrNode : WNode → Bool
  | .SpEntry | .Imm _ | .Add _ _ | .Sub _ _ => true
  | _ => false

/-- Every node `a` reaches is a stack-address node. -/
def SpTerm (A : WArena) (a : Nat) : Prop :=
  ∀ y, Reaches A a y → ∃ w, A[y]? = some w ∧ SpAddrNode w = true

theorem spTerm_of_node {A : WArena} {x : Nat} {w : WNode} (hx : A[x]? = some w)
    (hs : SpAddrNode w = true) (hk : ∀ k ∈ kidsW w, SpTerm A k.val) : SpTerm A x := by
  intro y hy
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨c, ⟨w', hw', -, k, hk', rfl⟩, hr⟩
  · exact ⟨w, hx, hs⟩
  · rw [hx] at hw'
    cases hw'
    exact hk k hk' y hr

/-- A stack-address tree is GC-stable. -/
theorem spTerm_stable {A : WArena} {a ep : Nat} {ub : Nat → Bool} (h : SpTerm A a) :
    Stable A ep ub a := by
  intro y hy
  obtain ⟨w, hw, hs⟩ := h y hy
  refine ⟨w, hw, ?_⟩
  cases w <;> simp_all [SpAddrNode, isValueNode, isReadLeaf, epOK, isCsr]

/-- A stack-address tree reaches no value node. -/
theorem spTerm_noVal {A : WArena} {a : Nat} (h : SpTerm A a) :
    ∀ y w, Reaches A a y → A[y]? = some w → isValueNode w = false := by
  intro y w hy hw
  obtain ⟨w', hw', hs⟩ := h y hy
  rw [hw] at hw'
  cases hw'
  cases w <;> simp_all [SpAddrNode, isValueNode]

/-- A stack-address tree stays one in a longer arena. -/
theorem SpTerm.up {A A' : WArena} {a : Nat} (pre : A <+: A') (h : SpTerm A a) : SpTerm A' a := by
  have down : ∀ y, Reaches A' a y → Reaches A a y := by
    intro y hy
    induction hy with
    | refl => exact .refl
    | tail _ hk ih =>
      obtain ⟨w, hw, nv, k, hk, rfl⟩ := hk
      obtain ⟨w0, hw0, -⟩ := h _ ih
      have e := BeamcProofs.CertCheck.EvalStable.prefix_getElem? pre hw0
      have hEq : w0 = w := Option.some.inj (e.symm.trans hw)
      subst hEq
      exact .tail ih ⟨_, hw0, nv, k, hk, rfl⟩
  intro y hy
  obtain ⟨w, hw, hs⟩ := h y (down y hy)
  exact ⟨w, BeamcProofs.CertCheck.EvalStable.prefix_getElem? pre hw, hs⟩

end BeamcProofs.CertCheck.HomesSp
