import BeamcProofs.RouteB.Checker.MachInv

/-!
# Machine trees and the stability of `evalW` (rule 5)

`MachTree ar x` (P1 12-13 21:21, V2 21:23; aligned with #1490 `b0031f88`): the subtree of segment
node `x` holds only nodes whose word `rebuild` can reproduce: `Imm`, environment leaves, the word
arithmetic, `Shift` with a shift code, `SetCC` with a compare code `≤ 11`, and the three read
leaves; children come before their parent. `check_segment` enforces it (fail-closed, V1b).

On a machine tree `evalW` does not depend on the fuel past `x + 1` nor on nodes appended to the
arena (`evalW_stable`), so a segment node has one word per step, `evalC`.
-/

namespace BeamcProofs.CertCheck.EvalStable

open Aeneas.Std
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W

/-- The children `evalNode` reads. -/
def kidsW : WNode → List U32
  | .InMem a _ => [a]
  | .Add a b | .Sub a b | .And a b | .Or a b | .Xor a b | .Mul a b => [a, b]
  | .Shift _ a _ => [a]
  | .Load a _ => [a]
  | .SetCC _ a b => [a, b]
  | .Opaque _ a b => [a, b]
  | .Op _ a b | .Fails _ a b => [a, b]
  | _ => []

/-- The nodes a machine tree may hold. -/
def allowedW : WNode → Bool
  | .Op .. | .Fails .. | .Load .. | .Opaque .. => false
  -- #1490 `b0031f88` (B): no value-side leaf in a target tree
  | .Val _ | .Int _ | .AtomC _ | .NilC | .FloatC _ | .LitC _ | .I64C _ | .BoolC _ | .F64C _ => false
  | .Shift s _ _ => (shiftOfCode s.val).isSome
  | .SetCC c _ _ => decide (c.val ≤ 12)
  -- `readSized` reads 8 bytes for any other width, while `disjoint` compares the declared width
  | .InMem _ w => decide (w.val = 1 ∨ w.val = 2 ∨ w.val = 4 ∨ w.val = 8)
  | _ => true

/-- Where the flags read leaf may stand: as both operands of a `SetCC` (a branch on the flags) or
not at all (`rebuild` resolves it to the flags node, not a word). -/
def flagsPlaced (ar : WArena) : WNode → Prop
  | .SetCC c a b =>
      isFlagsLeaf ar[a.val]? = isFlagsLeaf ar[b.val]? ∧
      (isFlagsLeaf ar[a.val]? = false → c.val ≤ 11)
  | w => ∀ k ∈ kidsW w, isFlagsLeaf ar[k.val]? = false

/-- **A machine tree** (on the word arena). -/
inductive MachTree (ar : WArena) : Nat → Prop
  | mk {x : Nat} {w : WNode} : ar[x]? = some w → allowedW w = true → flagsPlaced ar w →
      (∀ k ∈ kidsW w, k.val < x) → (∀ k ∈ kidsW w, MachTree ar k.val) → MachTree ar x

/-- `evalNode` reads its children only through `g`, and the arena only at the children. -/
theorem evalNode_congr {ar ar' : WArena} {E : WEnv} {ρ : Nat → BitVec 64} {R : Reads}
    {g g' : Nat → BitVec 64} {i : Nat} {w : WNode}
    (hg : ∀ k ∈ kidsW w, g k.val = g' k.val) (har : ∀ k ∈ kidsW w, ar[k.val]? = ar'[k.val]?) :
    evalNode ar E ρ R g i (some w) = evalNode ar' E ρ R g' i (some w) := by
  cases w <;> simp only [kidsW, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hg har <;> simp only [evalNode, u] <;>
    (try rw [hg.1, hg.2]) <;> (try rw [hg]) <;> (try simp only [har.1, har.2]) <;> (try rfl)

theorem prefix_getElem? {l l' : List WNode} (h : l <+: l') {i : Nat} {w : WNode}
    (hi : l[i]? = some w) : l'[i]? = some w := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi]

theorem evalW_stable_gen {ar : WArena} {E : WEnv} {ρ : Nat → BitVec 64}
    {R : Reads} {x : Nat} (mt : MachTree ar x) :
    ∀ ar', ar <+: ar' → ∀ f, x < f → evalW ar' E ρ R f x = evalW ar E ρ R (x + 1) x := by
  induction mt with
  | @mk x w hx _ _ hlt' hmt ih =>
    intro ar' pre f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [evalW]
    rw [prefix_getElem? pre hx, hx]
    apply evalNode_congr
    · intro k hk'
      have hlt := hlt' k hk'
      rw [ih k hk' ar' pre f' (by omega), ih k hk' ar (List.prefix_refl _) x (by omega)]
    · intro k hk'
      cases hmt k hk' with
      | mk hkx _ _ _ _ => rw [prefix_getElem? pre hkx, hkx]

/-- **`evalW` is stable on a machine tree**: any fuel above `x`, any arena extending `ar`. -/
theorem evalW_stable {ar ar' : WArena} (pre : ar <+: ar') {E : WEnv} {ρ : Nat → BitVec 64}
    {R : Reads} {x : Nat} (mt : MachTree ar x) :
    ∀ f, x < f → evalW ar' E ρ R f x = evalW ar E ρ R (x + 1) x :=
  evalW_stable_gen mt ar' pre

theorem flagsPlaced_congr {ar ar' : WArena} {w : WNode}
    (h : ∀ k ∈ kidsW w, ar[k.val]? = ar'[k.val]?) (hf : flagsPlaced ar w) : flagsPlaced ar' w := by
  cases w
  case SetCC c a b =>
    simp only [flagsPlaced] at hf ⊢
    rw [← h a (by simp [kidsW]), ← h b (by simp [kidsW])]; exact hf
  all_goals (simp only [flagsPlaced] at hf ⊢; intro k hk; rw [← h k hk]; exact hf k hk)

/-- A machine tree stays one in an extending arena. -/
theorem MachTree.mono {ar ar' : WArena} (pre : ar <+: ar') {x : Nat} (mt : MachTree ar x) :
    MachTree ar' x := by
  induction mt with
  | @mk x w hx ha hf hlt hmt ih =>
    refine .mk (prefix_getElem? pre hx) ha ?_ hlt ih
    have kid : ∀ k ∈ kidsW w, ar'[k.val]? = ar[k.val]? := fun k hk' => by
      cases hmt k hk' with
      | mk hkx _ _ _ _ => rw [prefix_getElem? pre hkx, hkx]
    exact flagsPlaced_congr (fun k hk => (kid k hk).symm) hf

/-- A machine tree of an extension lies in the original arena when its root does. -/
theorem MachTree.down {ar ar' : WArena} (pre : ar <+: ar') {x : Nat} (hx : x < ar.length)
    (mt : MachTree ar' x) : MachTree ar x := by
  induction mt with
  | @mk x w hw ha hf hlt _ ih =>
    have e : ar[x]? = some w := by
      obtain ⟨t, rfl⟩ := pre
      rw [List.getElem?_append_left hx] at hw; exact hw
    have kid : ∀ k ∈ kidsW w, ar'[k.val]? = ar[k.val]? := fun k hk' => by
      obtain ⟨t, rfl⟩ := pre
      rw [List.getElem?_append_left (by have := hlt k hk'; omega)]
    refine .mk e ha ?_ hlt (fun k hk' => ih k hk' (by have := hlt k hk'; omega))
    exact flagsPlaced_congr kid hf

/-- The word of segment node `x` at a step (`evalW` with the fuel `x + 1`). -/
def evalC (ar : WArena) (E : WEnv) (ρ : Nat → BitVec 64) (R : Reads) (x : Nat) : BitVec 64 :=
  evalW ar E ρ R (x + 1) x

end BeamcProofs.CertCheck.EvalStable
