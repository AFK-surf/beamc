import BeamcProofs.RouteB.E2.TermCmpCode
import BeamcProofs.RouteB.E2.TermCmpView

/-!
**`TERMCMP-ROW-CARRY`** (P1, 12-16; with BIFCMP-EPOCH-CARRY): the runtime row's contract, at the
W_TERM_CMP decision, as the `row` premise of L1's `term_cmp_path_sound`.

The walk's environment takes the runtime's comparison as `viewCmp` (`TermCmpView.lean`), whose word has
the row's contract for the terms its operand words represent in the view it is read in. A comparison node
holds that word in the view its epoch opened with (`TermCmpVal`, CMPMEM-COH), so every node of an epoch
that opened with the environment's view has the contract in it (`cmpTrue_of_val`). The view is that of the
path's start or last barrier and stays across a `B_BIFCMP` (`cohAtP_newEpochCarry`), and at each call it is below the machine's, where `viewCmp` is the runtime's
word (`viewCmp_row`).
-/

namespace BeamcProofs.RouteB.E2.TermCmp

open BeamcProofs.Sim BeamcProofs.Spec BeamcProofs.SsaSym.W
open BeamcProofs.Sim.ReprRules

/-- **The walk's comparison has `beamrt_bif_cmp`'s contract** in `E`'s view, for every pair of words. -/
def CmpLaw (names : List String) (E : WEnv) : Prop :=
  ∀ x M wa wb, CmpHolds names E.view x wa wb (E.termCmpWord E.view x M wa wb)

theorem cmpLaw_of_viewCmp {names : List String}
    {tc : BitVec 64 → Memory → BitVec 64 → BitVec 64 → BitVec 64} {E : WEnv}
    (hE : E.termCmpWord = viewCmp names tc) : CmpLaw names E := fun x M wa wb => by
  rw [hE]
  exact viewCmp_holds names tc E.view x M wa wb

/-- **Every resolved comparison node of `A` has `beamrt_bif_cmp`'s contract** in `E`'s view, where its
epoch opened with that view. -/
def CmpTrue (names : List String) (A : WArena) (E : WEnv) (ρ : Nat → BitVec 64) : Prop :=
  ∀ i (k a b : Aeneas.Std.U32) e n x, A[i]? = some (.Opaque k a b) →
    u k = termCmpCode e n x → x < 2 → e < termCmpEpochs → n < termCmpWrites →
    E.memAt.view e = E.view → ∀ va vb, FullRepr E.view (ρ (u a)) va → FullRepr E.view (ρ (u b)) vb →
      BifCmpResult names (decide (x ≠ 0)) va vb (ρ i)

theorem cmpTrue_of_val {names : List String} {A : WArena} {E : WEnv} {ρ : Nat → BitVec 64}
    (tv : TermCmpVal A E ρ) (law : CmpLaw names E) : CmpTrue names A E ρ := by
  intro i k a b e n x hn hk hx he hw hv va vb ra rb
  rw [tv i k a b e n x hn hk hx he hw, hv, ← decide_ofNat_ne hx]
  exact law _ _ _ _ va vb ra rb

end BeamcProofs.RouteB.E2.TermCmp
