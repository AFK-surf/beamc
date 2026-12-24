import BeamcProofs.RouteB.Checker.EpochFacts
import BeamcProofs.RouteB.E2.TermCmpCode
import BeamcProofs.Sim.ReprRules.TermCmp

/-!
# What `Ok` owes the src decisions (DECIDE-SOUND; B3)

The run facts `justifies`' soundness reads, stated over the walk record so that `Ok` / `EpochOk`
(`RunOk.lean`) can carry them:

* `DecidedTrue`: the src decisions already recorded are true (`Ok`, once per run);
* `TermCmpRun`: the resolved comparisons an epoch's literals read have `beamrt_bif_cmp`'s contract
  (`EpochOk`, per epoch).

`LitPtr`, the third, is a field of `EnvSide` (`EpochFacts.lean`).
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W BeamcProofs.Sim BeamcProofs.Spec
open BeamcProofs.RouteB.Checker.MachInv (wArena)
open BeamcProofs.RouteB.E2.TermCmp (termCmpCode termCmpEpochs termCmpWrites)

/-- `lit` is a target literal the walk recorded in epoch `ep`. -/
def EpochLit (ps : certcheck_mach.path_check.P) (ep lit : Std.U32) : Prop :=
  ∃ step pol, (step, lit, pol, ep) ∈ ps.lit_at.val

/-- **The comparisons the literals of epoch `ep` read**, of epochs `floor ..= ep`: a node
`TermCmp(x, a, b, e, n)` below a recorded literal of `ep` holds a word that `beamrt_bif_cmp` may
return for any values its operand words represent in the epoch's view. The arena also holds the
comparisons of other paths, which this run did not make: nothing is said of them.
`names`: the atom names the term order reads (`V.names`). -/
def TermCmpRun (names : List String) (ps : certcheck_mach.path_check.P) (floor ep : Std.U32)
    (T : BeamcCore.Opt.ssa_sym.sym.Arena) (E : WEnv) (ρ : Nat → BitVec 64) : Prop :=
  ∀ (lit : Std.U32) (i : Nat) (k a b : Std.U32) (e n x : Nat), EpochLit ps ep lit →
    BeamcProofs.CertCheck.Live.Reaches (wArena T) lit.val i →
    (wArena T)[i]? = some (.Opaque k a b) →
    k.val = termCmpCode e n x → x < 2 → e < termCmpEpochs → n < termCmpWrites →
    floor.val ≤ e → e ≤ ep.val →
    ∀ va vb, FullRepr E.view (ρ a.val) va → FullRepr E.view (ρ b.val) vb →
      BeamcProofs.Sim.ReprRules.BifCmpResult names (decide (x ≠ 0)) va vb (ρ i)

/-- **The recorded src decisions are true**: each is a machine-word node (about which the value
layer says nothing) or a src condition with that value. The src run has executed every one of
them, so the value exists; this is not conditional on it. -/
def DecidedTrue (V : BeamcProofs.SsaSym.Env) (T : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ p ∈ ps.decided.val,
    (∃ w, (BeamcProofs.SsaSym.Ext.absArena T)[p.1.val]? = some (.word w)) ∨
    BeamcProofs.SsaSym.denoteFails (BeamcProofs.SsaSym.Ext.absArena T) V p.1.val = some p.2 ∨
    BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena T) V p.1.val = some (.bool p.2)

end BeamcProofs.RouteB.Cut.Word
