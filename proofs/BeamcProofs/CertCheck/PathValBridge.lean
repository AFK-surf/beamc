import BeamcProofs.CertCheck.AddSound
import BeamcProofs.RouteB.Checker.MachInv

/-!
# From P1's `PathVal` to the node equations `add` / `alu` read (`SumVal`)

`PathVal (wArena ar) E R ρ` (`RouteB/Checker/MachInv.lean`) states the node equations on the word
arena; `SumVal ρ ar` (`AddSound.lean`) states the ones `Arena::add` / `alu` read, on the extracted
arena. `SumVal.ofPathVal` is the bridge (plus the arena size bound `MAX_NODES` keeps).
-/

namespace BeamcProofs.CertCheck.PathValBridge

open Aeneas Aeneas.Std
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W

theorem wArena_getElem? (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (i : Nat) :
    (wArena ar)[i]? = (ar.nodes.val[i]?).map ofExtractedLeaf := by
  rw [wArena, List.getElem?_map]

theorem w_of {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {i : Nat} {n : BeamcCore.Opt.ssa_sym.sym.Node}
    (h : ar.nodes.val[i]? = some n) : (wArena ar)[i]? = some (ofExtractedLeaf n) := by
  rw [wArena_getElem?, h]; rfl

theorem ofNat_val (c : Std.U64) : BitVec.ofNat 64 c.val = c.bv := by
  show BitVec.ofNat 64 c.bv.toNat = c.bv
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The bridge**: a coherent path valuation gives the node equations of `add` / `alu`. -/
theorem SumVal.ofPathVal {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv}
    {ρ : Nat → BitVec 64} (hp : PathVal (wArena ar) E ρ) (small : ar.nodes.val.length ≤ 4294967295) :
    SumVal ρ ar where
  imm i c h := by rw [hp.imm i c (w_of h), ofNat_val]
  add i a b h := hp.add i a b (w_of h)
  sub i a b h := hp.sub i a b (w_of h)
  small := small
  band i a b h := hp.band i a b (w_of h)
  bor i a b h := hp.bor i a b (w_of h)
  bxor i a b h := hp.bxor i a b (w_of h)
  mul i a b h := hp.mul i a b (w_of h)

end BeamcProofs.CertCheck.PathValBridge
