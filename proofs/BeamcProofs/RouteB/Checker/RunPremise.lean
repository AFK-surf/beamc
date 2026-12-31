import BeamcProofs.RouteB.Checker.EpochFacts
import BeamcProofs.RouteB.E2.TermCmpCode
import BeamcProofs.Sim.ReprRules.TermCmp
import BeamcProofs.SsaSym.SrcDecided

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

/-- Every entry `(litId, elems)` of `ps.lit_tuples` describes a tuple literal in `V.literal`
whose elements are encoded by the immediate words `elems` (independent of heap view `h`).
`V.names.Nodup` ensures distinct atom words compare unequal under `==`. -/
def LitTuplesOk (V : BeamcProofs.SsaSym.Env) (ps : certcheck_mach.path_check.P) : Prop :=
  V.names.Nodup ∧
  ∀ (litId : Std.U32) (elems : alloc.vec.Vec Std.U64),
    (litId, elems) ∈ ps.lit_tuples.val →
    ∀ v, V.literal litId.val = some v →
      ∃ vs : List FullVal, v = .tuple vs ∧
        ∃ hlen : vs.length = elems.val.length,
        elems.val.length < 2 ^ 58 ∧
        ∀ (k : Nat) (hk : k < elems.val.length),
          (∀ h : HeapView, FullRepr h (BitVec.ofNat 64 elems.val[k].val) (vs[k]'(by omega))) ∧
          (elems.val[k].val &&& 15 ≠ 15 →
            (∃ id, vs[k]'(by omega) = .atom id) ∨ vs[k]'(by omega) = .nil)

/-- A `Node.Val` produced by an admitted `PrimResult::Query` `B_PRIM` barrier has lane `.Bool`. -/
def PrimBoolRun (ps : certcheck_mach.path_check.P) (ep : Std.U32)
    (T : BeamcCore.Opt.ssa_sym.sym.Arena) (E : WEnv) : Prop :=
  ∀ cond : Std.U32, ∀ v, T.nodes.val[cond.val]? = some (.Val v) →
    E.live cond.val →
    certcheck_mach.path_check.is_prim_query_bar ps cond ep = ok true →
    ∀ t w, E.valNode cond.val = some (t, w) → t = .Bool

/-- **The recorded src decisions are true** (`Decides`): each is a src condition with that value. The
src run has executed every one of them, so the value exists; this is not conditional on it. -/
def DecidedTrue (V : BeamcProofs.SsaSym.Env) (T : BeamcCore.Opt.ssa_sym.sym.Arena)
    (ps : certcheck_mach.path_check.P) : Prop :=
  ∀ p ∈ ps.decided.val,
    BeamcProofs.SsaSym.Ext.Decides (BeamcProofs.SsaSym.Ext.absArena T) V p

end BeamcProofs.RouteB.Cut.Word
