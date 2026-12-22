import BeamcProofs.RouteB.Checker.RunOk

/-!
# `Ok` by epochs: the definitions (EVENT-STEP; LV)

`EpochOk` is `Ok`'s clause for one epoch, `EpsOk` that of the epochs already completed, which the cut
walk's invariant carries (`CutInv.SrcPart`); `OkBelow` adds the arena's shape. How they give `Ok` at a
barrier, and what the current epoch's valuation gives: `OkEpoch.lean`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym (Env)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)

/-- **`Ok`'s clause for one epoch**: a valuation of the epoch, the epoch's literals true and live. -/
def EpochOk (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (a : BeamcCore.Opt.ssa_sym.sym.Arena)
    (q : certcheck_mach.path_check.P) (ep : Std.U32) : Prop :=
  ∃ (Ew : WEnv) (ρ : Nat → BitVec 64),
    PathVal (wArena a) Ew ρ ∧ Ew.epoch = ep.val ∧ ValSem f V a Ew ∧
    (∀ now, certcheck_mach.path_check.lits_at q ep = ok now →
      LitsTrue ρ now ∧ LitsLive Ew a now ∧ ∀ p ∈ now.v.val, p.1.val < a.nodes.val.length) ∧
    ∀ step lit pol, certcheck_mach.path_check.lit_ep_of q step = ok (some (lit, pol, ep)) →
      LitTrue ρ lit.val pol ∧ LiveSub Ew a lit ∧ lit.val < a.nodes.val.length

/-- **`Ok`'s clause for the completed epochs**, those below `e`. -/
def EpsOk (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (a : BeamcCore.Opt.ssa_sym.sym.Arena)
    (q : certcheck_mach.path_check.P) (e : Nat) : Prop :=
  ∀ step0 lit0 pol0 ep, certcheck_mach.path_check.lit_ep_of q step0 = ok (some (lit0, pol0, ep)) →
    ep.val < e → EpochOk f V a q ep

/-- `EpsOk` with the arena's shape. -/
def OkBelow (f : BeamcCore.Opt.ssa.SsaFunction) (V : Env) (a : BeamcCore.Opt.ssa_sym.sym.Arena)
    (q : certcheck_mach.path_check.P) (e : Nat) : Prop :=
  KidsIn a ∧ ArenaWF a ∧ EpsOk f V a q e

end BeamcProofs.RouteB.Cut.Word
