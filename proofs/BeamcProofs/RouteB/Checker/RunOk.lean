import BeamcProofs.RouteB.Checker.WordRule

/-! # The run invariant `Ok` of the src/tgt path walk (CUT-SWITCH rules 8 / 9 / 6)

B3's definition (12-15 04:58, owner B3; lands with the `JustifiesFails` PR). Held here so that
rule 8 (`OkStep`, P2), rule 9 (`justifies`, B3) and rule 6 (`pair_barrier_ok`, P1) state their
preservation lemmas against one definition until then.

For every target literal the walk has recorded (`lit_ep_of q step`) before the next unpaired barrier
(`before_next_bar`, EVENT-STEP; a run paused at that barrier need not reach a later one): a coherent valuation ρ of the
word arena (`PathVal`) in the literal's epoch, the value layer's meaning of the value nodes
(`ValSem`), the path literals of that epoch (`lits_at`, EVENT-STEP: never a later epoch's) and this
literal true and live, and every literal an arena node
(P2/B3 12-15 04:59: so that src nodes interned later are never one of them); and no node has a
dangling machine child (`KidsIn`). The walk state is read
only through `lits`, `lit_at`, `lits_ep`, `bars` and `next_bar` (`OkLits`). -/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)

/-- Every child of a node (machine or value side, `kidsW`) other than `NONE` is an earlier node
(topological order; P2/B3 12-15 06:54): the walk only interns nodes over ids it already has. -/
def KidsIn (a : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ (x : Nat) (w : BeamcProofs.SsaSym.W.WNode), (wArena a)[x]? = some w →
    ∀ k ∈ BeamcProofs.CertCheck.EvalStable.kidsW w, k ≠ ssa_sym.sym.NONE → k.val < x

def Ok (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (a : BeamcCore.Opt.ssa_sym.sym.Arena) (q : certcheck_mach.path_check.P) : Prop :=
  KidsIn a ∧ ArenaWF a ∧
  ∀ step0 lit0 pol0 ep, certcheck_mach.path_check.lit_ep_of q step0 = ok (some (lit0, pol0, ep)) →
    certcheck_mach.path_check.before_next_bar q ep = ok true →
    ∃ (Ew : BeamcProofs.SsaSym.W.WEnv) (ρ : Nat → BitVec 64),
      PathVal (wArena a) Ew ρ ∧ Ew.epoch = ep.val ∧ ValSem f V a Ew ∧
      (∀ now, certcheck_mach.path_check.lits_at q ep = ok now →
        LitsTrue ρ now ∧ LitsLive Ew a now ∧ ∀ p ∈ now.v.val, p.1.val < a.nodes.val.length) ∧
      ∀ step lit pol, certcheck_mach.path_check.lit_ep_of q step = ok (some (lit, pol, ep)) →
        LitTrue ρ lit.val pol ∧ LiveSub Ew a lit ∧ lit.val < a.nodes.val.length

/-- `Ok` reads the walk state only through `lits`, `lit_at`, `lits_ep`, `bars` and
`next_bar`. -/
theorem Ok.lits {f V a} {q q' : certcheck_mach.path_check.P} (hl : q'.lits = q.lits)
    (ha : (q'.lit_at, q'.lits_ep, q'.bars, q'.next_bar) = (q.lit_at, q.lits_ep, q.bars, q.next_bar)) (h : Ok f V a q) : Ok f V a q' := by
  obtain ⟨ha, ha'⟩ := Prod.mk.inj ha
  obtain ⟨he, ha'⟩ := Prod.mk.inj ha'
  obtain ⟨hb, hn⟩ := Prod.mk.inj ha'
  have sameL : ∀ ep, certcheck_mach.path_check.lits_at q' ep = certcheck_mach.path_check.lits_at q ep := by
    intro ep
    simp only [certcheck_mach.path_check.lits_at, hl, he]
  have sameB : ∀ ep, certcheck_mach.path_check.before_next_bar q' ep =
      certcheck_mach.path_check.before_next_bar q ep := by
    intro ep
    simp only [certcheck_mach.path_check.before_next_bar, hb, hn]
  have same : ∀ st, certcheck_mach.path_check.lit_ep_of q' st = certcheck_mach.path_check.lit_ep_of q st := by
    intro st
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, ha]
  refine ⟨h.1, h.2.1, fun step0 lit0 pol0 ep e bn => ?_⟩
  rw [same] at e
  rw [sameB] at bn
  obtain ⟨Ew, ρ, pv, hep, vs, lts, inner⟩ := h.2.2 step0 lit0 pol0 ep e bn
  refine ⟨Ew, ρ, pv, hep, vs, fun now hn => lts now (by rw [← sameL]; exact hn),
    fun st l p e2 => inner st l p (by rw [← same]; exact e2)⟩

end BeamcProofs.RouteB.Cut.Word
