import BeamcProofs.RouteB.Checker.RunOk

/-!
# `Ok` by epochs: the definitions (EVENT-STEP; LV)

`EpochOk` (`RunOk.lean`) is `Ok`'s clause for one epoch, `EpsOk` that of the epochs already completed, which the cut
walk's invariant carries (`CutInv.SrcPart`); `OkBelow` adds the arena's shape. How they give `Ok` at a
barrier, and what the current epoch's valuation gives: `OkEpoch.lean`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym (Env)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)

/-- **`Ok`'s clause for the completed epochs**, those below `e`, and the src decisions recorded so far true. -/
def EpsOk (S : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (a : BeamcCore.Opt.ssa_sym.sym.Arena)
    (q : certcheck_mach.path_check.P) (e : Nat) : Prop :=
  DecidedTrue V a q ∧
  ∀ step0 lit0 pol0 ep, certcheck_mach.path_check.lit_ep_of q step0 = ok (some (lit0, pol0, ep)) →
    ep.val < e → EpochOk S f V a q ep

/-- `EpsOk` with the arena's shape and its literals linked. -/
def OkBelow (S : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (a : BeamcCore.Opt.ssa_sym.sym.Arena)
    (q : certcheck_mach.path_check.P) (e : Nat) : Prop :=
  KidsIn a ∧ ArenaWF a ∧ LitsIn S a ∧ EpsOk S f V a q e

end BeamcProofs.RouteB.Cut.Word
