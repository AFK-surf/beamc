import BeamcProofs.RouteB.Checker.WordRule

/-! # The run invariant `Ok` of the src/tgt path walk (CUT-SWITCH rules 8 / 9 / 6)

B3's definition (12-15 04:58, owner B3; lands with the `JustifiesFails` PR). Held here so that
rule 8 (`OkStep`, P2), rule 9 (`justifies`, B3) and rule 6 (`pair_barrier_ok`, P1) state their
preservation lemmas against one definition until then.

For every target literal the walk has recorded (`lit_ep_of q step`): a coherent valuation ρ of the
word arena (`PathVal`) in the literal's epoch, the value layer's meaning of the value nodes
(`ValSem`), the path literals and this literal true and live, and every literal an arena node
(P2/B3 12-15 04:59: so that src nodes interned later are never one of them); and no node has a
dangling machine child (`KidsIn`). The walk state is read
only through `lits`, `lit_at` and `alive` (`OkLits`). -/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)

/-- Every child of a node (machine or value side, `kidsW`) other than `NONE` is an earlier node
(topological order; P2/B3 12-15 06:54): the walk only interns nodes over ids it already has. -/
def KidsIn (a : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ (x : Nat) (w : BeamcProofs.SsaSym.W.WNode), (wArena a)[x]? = some w →
    ∀ k ∈ BeamcProofs.CertCheck.EvalStable.kidsW w, k ≠ ssa_sym.sym.NONE → k.val < x

/-- The arena is well-formed on the value side (Mirror's `Arena.WF`: operands are earlier nodes) and
no node has index `NONE` (B3 12-15 07:07, rule 9's `VlkLive`). -/
def ArenaWF (a : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  BeamcProofs.SsaSym.Arena.WF (BeamcProofs.SsaSym.Ext.absArena a) ∧ a.nodes.val.length ≤ 4294967295

def Ok (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (a : BeamcCore.Opt.ssa_sym.sym.Arena) (q : certcheck_mach.path_check.P) : Prop :=
  KidsIn a ∧ ArenaWF a ∧
  -- `TYPED-ARENA` (LV 12-17): the arena's operations are typed at every walk state, not only under
  -- a recorded literal (`ValSem.typed`), so rule 6's `typedEnd` has a supplier.
  BeamcProofs.SsaSym.TypedOps f (BeamcProofs.SsaSym.Ext.absArena a) ∧
  ∀ step0 lit0 pol0 ep, certcheck_mach.path_check.lit_ep_of q step0 = ok (some (lit0, pol0, ep)) →
    ∃ (Ew : BeamcProofs.SsaSym.W.WEnv) (ρ : Nat → BitVec 64),
      PathVal (wArena a) Ew ρ ∧ Ew.epoch = ep.val ∧ ValSem f V a Ew ∧
      LitsTrue ρ q.lits ∧ LitsLive Ew a q.lits ∧ (∀ p ∈ q.lits.v.val, p.1.val < a.nodes.val.length) ∧
      -- `AliveLive` (Fable 12-17 00:49 P1-2, row `DERIVE-ALIVE-LIVE`): the leaves the checker
      -- counts alive in `ep` are live (`derive_run`'s Γ.alive, `word_rule`'s `alive_at`)
      (∀ e ∈ q.alive.val, e.1 = ep → ∀ x ∈ e.2.val, Ew.live x.val ∧ x.val < a.nodes.val.length) ∧
      ∀ step lit pol, certcheck_mach.path_check.lit_ep_of q step = ok (some (lit, pol, ep)) →
        LitTrue ρ lit.val pol ∧ LiveSub Ew a lit ∧ lit.val < a.nodes.val.length

/-- `Ok` reads the walk state only through `lits`, `lit_at` and `alive`. -/
theorem Ok.lits {f V a} {q q' : certcheck_mach.path_check.P} (hl : q'.lits = q.lits)
    (ha : q'.lit_at = q.lit_at) (hal : q'.alive = q.alive) (h : Ok f V a q) : Ok f V a q' := by
  have same : ∀ st, certcheck_mach.path_check.lit_ep_of q' st = certcheck_mach.path_check.lit_ep_of q st := by
    intro st
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, ha]
  refine ⟨h.1, h.2.1, h.2.2.1, fun step0 lit0 pol0 ep e => ?_⟩
  rw [same] at e
  obtain ⟨Ew, ρ, pv, hep, vs, lt, ll, lslt, alv, inner⟩ := h.2.2.2 step0 lit0 pol0 ep e
  refine ⟨Ew, ρ, pv, hep, vs, by rw [hl]; exact lt, by rw [hl]; exact ll, by rw [hl]; exact lslt,
    by rw [hal]; exact alv, fun st l p e2 => inner st l p (by rw [← same]; exact e2)⟩

end BeamcProofs.RouteB.Cut.Word
