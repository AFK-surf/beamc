import BeamcProofs.CertCheck.Coh
import BeamcProofs.CertCheck.AddSound

/-!
# Live value nodes (P1 12-14 21:42, (L))

After a collection only the value nodes the roots / kept locations reach are represented in the
new view (`WEnv.live`, `PathVal.value`). The walk keeps **`LiveCover`**: every value node a
target-side location reaches is live. The target side is the state's registers, its memory writes
(address and value), its tag facts, its terms and the epoch's entry registers (`epoch_regs`); the
source environment is not covered (dead value nodes stay there after a collection; a source use
goes through a target pairing: barrier arguments by node equality, decisions by a literal
subgraph).
-/

namespace BeamcProofs.CertCheck.Live

open Aeneas.Std
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.EvalStable

/-- `c` is a machine-side child of `x`: a child of a node that is not a value node (a value node's
word is its own representation, `PathVal.value`; its operands are the value layer's, not words the
target reads). -/
def Kid (A : WArena) (x c : Nat) : Prop :=
  ∃ w, A[x]? = some w ∧ isValueNode w = false ∧ ∃ k ∈ kidsW w, u k = c

/-- `y` is reachable from `x` through children. -/
def Reaches (A : WArena) : Nat → Nat → Prop := Relation.ReflTransGen (Kid A)

/-- A node the target state names. -/
def StateNode (st : certcheck_mach.MState) (x : Nat) : Prop :=
  (∃ e ∈ st.regs.val, e.2.val = x) ∨ (∃ e ∈ st.mem.val, e.1.val = x ∨ e.2.2.val = x) ∨
    (∃ e ∈ st.tags.val, e.1.val = x) ∨ (∃ e ∈ st.epoch_regs.val, e.2.val = x) ∨
    (∃ t ∈ st.terms.val, t.val = x)

/-- **`LIVE-COVER`**: every value node a target-side location reaches is live. -/
def LiveCover (A : WArena) (E : WEnv) (st : certcheck_mach.MState) : Prop :=
  ∀ x, StateNode st x → ∀ y, Reaches A x y → (A[y]?.any isValueNode) = true → E.live y

/-- With every node live (the default before any collection) the cover holds. -/
theorem liveCover_of_all {A : WArena} {E : WEnv} {st : certcheck_mach.MState}
    (h : ∀ i, E.live i) : LiveCover A E st :=
  fun _ _ y _ _ => h y

/-- A node reachable in a prefix of the arena is reachable in the arena. -/
theorem Reaches.of_prefix {A A' : WArena} (pre : A <+: A') {x y : Nat} (h : Reaches A x y) :
    Reaches A' x y := by
  induction h with
  | refl => exact .refl
  | tail _ hk ih =>
    obtain ⟨w, hw, nv, k, hk, rfl⟩ := hk
    exact .tail ih ⟨w, BeamcProofs.CertCheck.AddSound.prefix_getElem? pre hw, nv, k, hk, rfl⟩

/-- **`LitsLive`** (P1 12-15 01:30): every value node a path literal reaches is live. -/
def LitsLive (A : WArena) (E : WEnv) (pre : certcheck_word.Lits) : Prop :=
  ∀ p ∈ pre.v.val, ∀ y, Reaches A p.1.val y → (A[y]?.any isValueNode) = true → E.live y

end BeamcProofs.CertCheck.Live
