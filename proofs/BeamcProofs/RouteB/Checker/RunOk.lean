import BeamcProofs.RouteB.Checker.EpochFacts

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
only through `lits`, `lit_at`, `lits_ep`, `bars`, `next_bar` and `alive` (`OkLits`). -/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)

/-- Every child of a node (machine or value side, `kidsW`) other than `NONE` is an earlier node
(topological order; P2/B3 12-15 06:54): the walk only interns nodes over ids it already has. -/
def KidsIn (a : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ (x : Nat) (w : BeamcProofs.SsaSym.W.WNode), (wArena a)[x]? = some w →
    ∀ k ∈ BeamcProofs.CertCheck.EvalStable.kidsW w, k ≠ ssa_sym.sym.NONE → k.val < x

/-- **Every `Literal n` node of `T` is a linked literal.** `wexpand`'s `LitC` row interns `Literal n`
for any `n`, linked or not, so this comes from the walk's final arena (it holds of every prefix,
`LitsIn.of_prefix`). -/
def LitsIn (S : Nat → Prop) (T : BeamcCore.Opt.ssa_sym.sym.Arena) : Prop :=
  ∀ (i : Nat) (n : Std.U32), T.nodes.val[i]? = some (.Literal n) → S n.val

theorem LitsIn.of_prefix {S : Nat → Prop} {T T' : BeamcCore.Opt.ssa_sym.sym.Arena}
    (pre : T.nodes.val <+: T'.nodes.val) (h : LitsIn S T') : LitsIn S T := fun i n hi => by
  obtain ⟨t, ht⟩ := pre
  exact h i n (by rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi)

/-- **`Ok`'s clause for one epoch**: a valuation of the epoch, its environment's side facts
(`EnvSide`), the epoch's alive leaves live (`AliveLive`), and the epoch's literals true, live, old
and with their flags' meaning (`LitFlag`). `SideOf.EpochOk.side` turns it into what `RuleSound`
asks of the epoch. -/
def EpochOk (S : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (a : BeamcCore.Opt.ssa_sym.sym.Arena) (q : certcheck_mach.path_check.P) (ep : Std.U32) : Prop :=
  ∃ (Ew : BeamcProofs.SsaSym.W.WEnv) (ρ : Nat → BitVec 64),
    PathVal (wArena a) Ew ρ ∧ Ew.epoch = ep.val ∧ ValSem f V a Ew ∧
    EnvSide S V Ew ∧ AliveLive a q ep Ew ∧
    (∀ now, certcheck_mach.path_check.lits_at q ep = ok now →
      LitsTrue ρ now ∧ LitsLive Ew a now ∧ (∀ p ∈ now.v.val, p.1.val < a.nodes.val.length) ∧
        ∀ p ∈ now.v.val, LitFlag (wArena a) ρ p.1.val) ∧
    ∀ step lit pol, certcheck_mach.path_check.lit_ep_of q step = ok (some (lit, pol, ep)) →
      LitTrue ρ lit.val pol ∧ LiveSub Ew a lit ∧ lit.val < a.nodes.val.length ∧
        LitFlag (wArena a) ρ lit.val

/-- **The run invariant**: the arena's shape, its literals linked, and `EpochOk` at the epoch of every recorded literal
before the next unpaired barrier. `S`: the linked literals (`EnvSide`). -/
def Ok (S : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (a : BeamcCore.Opt.ssa_sym.sym.Arena) (q : certcheck_mach.path_check.P) : Prop :=
  KidsIn a ∧ ArenaWF a ∧ LitsIn S a ∧
  ∀ step0 lit0 pol0 ep, certcheck_mach.path_check.lit_ep_of q step0 = ok (some (lit0, pol0, ep)) →
    certcheck_mach.path_check.before_next_bar q ep = ok true → EpochOk S f V a q ep

/-- `EpochOk` reads the record only through its literals and `alive`. -/
theorem EpochOk.lits {S f V a} {q q' : certcheck_mach.path_check.P} {ep : Std.U32}
    (hl : q'.lits = q.lits) (ha : q'.lit_at = q.lit_at) (he : q'.lits_ep = q.lits_ep)
    (hv : q'.alive = q.alive) (h : EpochOk S f V a q ep) : EpochOk S f V a q' ep := by
  have sameL : certcheck_mach.path_check.lits_at q' ep = certcheck_mach.path_check.lits_at q ep := by
    simp only [certcheck_mach.path_check.lits_at, hl, he]
  have same : ∀ st, certcheck_mach.path_check.lit_ep_of q' st = certcheck_mach.path_check.lit_ep_of q st := by
    intro st
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, ha]
  obtain ⟨Ew, ρ, pv, hep, vs, es, al, lts, inner⟩ := h
  exact ⟨Ew, ρ, pv, hep, vs, es, al.record hv, fun now hn => lts now (by rw [← sameL]; exact hn),
    fun st l p e2 => inner st l p (by rw [← same]; exact e2)⟩

/-- `Ok` reads the walk state only through `lits`, `lit_at`, `lits_ep`, `bars`, `next_bar` and
`alive`. -/
theorem Ok.lits {S f V a} {q q' : certcheck_mach.path_check.P} (hl : q'.lits = q.lits)
    (ha : (q'.lit_at, q'.lits_ep, q'.bars, q'.next_bar, q'.alive) =
      (q.lit_at, q.lits_ep, q.bars, q.next_bar, q.alive)) (h : Ok S f V a q) : Ok S f V a q' := by
  obtain ⟨ha, ha'⟩ := Prod.mk.inj ha
  obtain ⟨he, ha'⟩ := Prod.mk.inj ha'
  obtain ⟨hb, ha'⟩ := Prod.mk.inj ha'
  obtain ⟨hn, hv⟩ := Prod.mk.inj ha'
  refine ⟨h.1, h.2.1, h.2.2.1, fun step0 lit0 pol0 ep e bn => EpochOk.lits hl ha he hv ?_⟩
  refine h.2.2.2 step0 lit0 pol0 ep ?_ ?_
  · rw [← e]
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, ha]
  · rw [← bn]
    simp only [certcheck_mach.path_check.before_next_bar, hb, hn]

end BeamcProofs.RouteB.Cut.Word
