import BeamcProofs.RouteB.Checker.WordRule

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)

/-! ## `JustifiesWord` (rule 9's word-layer conjunct, lead ruling 12-16 11:36, owner B3)

`JustifiesFails` speaks about `denote`, which is `none` on a machine-word node (`absNode … = .word`).
A decision on such a node (U1-NV's `raised := SetCC(Eq, res₀, NONVALUE)`) is read at the word layer:
under any valuation `(Ew, ρ)` of the decision's epoch that is coherent over the output arena
(`PathVal`), with every path literal of that epoch true and `ValSem`, the node's word is
`boolWord holds`. -/

/-- The epoch of a decision's literal (`Derive` / `FromTgtWord` read it with `lit_ep_of ps step`;
the other decisions have none and leave `ep` free). -/
def DecisionEpoch (ps : certcheck_mach.path_check.P) : certfmt.Decision → Std.U32 → Prop
  | .FromTgtWord step _ _ _, ep => ∃ l pol, certcheck_mach.path_check.lit_ep_of ps step = ok (some (l, pol, ep))
  | .Derive step _ _, ep => ∃ l pol, certcheck_mach.path_check.lit_ep_of ps step = ok (some (l, pol, ep))
  | _, _ => True

/-- The node at `i` is a machine-word node (`absNode` maps it to `.word`). -/
def IsWordNode (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (i : Nat) : Prop :=
  ∃ n w, ar.nodes.val[i]? = some n ∧ BeamcProofs.SsaSym.Ext.absNode n = .word w

/-- **`JustifiesWord`** (rule 9, word layer). -/
def JustifiesWord (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) : Prop :=
  ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (node : Std.U32) (holds : Bool) w ar' w',
    certcheck_mach.path_check.justifies ar ps px d node holds w = ok (true, ar', w') →
    ar'.overflow = false → IsWordNode ar' node.val →
    ∀ (Ew : WEnv) (ρ : Nat → BitVec 64) (ep : Std.U32),
      DecisionEpoch ps d ep →
      PathVal (wArena ar') Ew ρ → Ew.epoch = ep.val → ValSem f V ar' Ew →
      (∀ step (l : Std.U32) pol,
        certcheck_mach.path_check.lit_ep_of ps step = ok (some (l, pol, ep)) → LitTrue ρ l.val pol) →
      ρ node.val = BeamcProofs.Sim.boolWord holds

end BeamcProofs.RouteB.Cut.Word
