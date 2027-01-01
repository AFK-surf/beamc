import BeamcProofs.RouteB.Checker.RunPremise
import BeamcProofs.SsaSym.SrcDecided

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
dangling machine child (`KidsIn`).

What the src decisions read of the run (DECIDE-SOUND, `RunPremise.lean`): every src decision recorded so
far is true (`DecidedTrue`), and in each epoch the comparisons its literals read have `beamrt_bif_cmp`'s
contract (`TermCmpRun`).

The walk state is read only through `lits`, `decided`, `gc_epochs`, `lit_at`, `lits_ep`, `bars`,
`next_bar` and `alive` (`OkLits`). -/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf PathVal)
open BeamcProofs.SsaSym.W (WEnv)
open BeamcProofs.SsaSym.Ext (absArena NewDec)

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
(`EnvSpan`), the epoch's alive leaves live (`AliveLive`), the epoch's literals true, live, old
and with their flags' meaning (`LitFlag`), and the comparisons those literals read since the last
collection (`gc_floor`) right (`TermCmpRun`). `EpochOk.run` (`JustifiesSound.lean`) turns it into what a
decision asks of the epoch. -/
def EpochOk (S : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (a : BeamcCore.Opt.ssa_sym.sym.Arena) (q : certcheck_mach.path_check.P) (ep : Std.U32) : Prop :=
  ∃ (Ew : BeamcProofs.SsaSym.W.WEnv) (ρ : Nat → BitVec 64),
    PathVal (wArena a) Ew ρ ∧ Ew.epoch = ep.val ∧ ValSem f V a Ew ∧
    EnvSpan S V q.gc_epochs.val Ew ∧ AliveLive a q ep Ew ∧
    (∀ now, certcheck_mach.path_check.lits_at q ep = ok now →
      LitsTrue ρ now ∧ LitsLive Ew a now ∧ (∀ p ∈ now.v.val, p.1.val < a.nodes.val.length) ∧
        ∀ p ∈ now.v.val, LitFlag (wArena a) ρ p.1.val) ∧
    (∀ step lit pol, (step, lit, pol, ep) ∈ q.lit_at.val →
      LitTrue ρ lit.val pol ∧ LiveSub Ew a lit ∧ lit.val < a.nodes.val.length ∧
        LitFlag (wArena a) ρ lit.val) ∧
    (∀ floor, certcheck_mach.path_check.gc_floor (alloc.vec.Vec.deref q.gc_epochs) ep = ok floor →
      TermCmpRun V.names q floor ep a Ew ρ) ∧
    LitTuplesOk V q ∧
    PrimBoolRun q ep a Ew

/-- **The run invariant**: the arena's shape, its literals linked, the recorded src decisions true, and
`EpochOk` at the epoch of every recorded literal before the next unpaired barrier. `S`: the linked literals (`EnvSide`). -/
def Ok (S : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (a : BeamcCore.Opt.ssa_sym.sym.Arena) (q : certcheck_mach.path_check.P) : Prop :=
  KidsIn a ∧ ArenaWF a ∧ LitsIn S a ∧ DecidedTrue V a q ∧
  ∀ step0 lit0 pol0 ep, certcheck_mach.path_check.lit_ep_of q step0 = ok (some (lit0, pol0, ep)) →
    certcheck_mach.path_check.before_next_bar q ep = ok true → EpochOk S f V a q ep

/-! ## The recorded decisions -/

/-- True decisions stay true when the arena grows. -/
theorem DecidedTrue.prefix {V : BeamcProofs.SsaSym.Env} {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {q : certcheck_mach.path_check.P} (pre : absArena a <+: absArena a') (h : DecidedTrue V a q) :
    DecidedTrue V a' q := fun p hp => (h p hp).prefix pre

/-- The decisions a step added are true (`NewDec`), so all are. -/
theorem DecidedTrue.dec {V : BeamcProofs.SsaSym.Env} {a : BeamcCore.Opt.ssa_sym.sym.Arena}
    {q q' : certcheck_mach.path_check.P} (hd : NewDec (absArena a) V q q') (h : DecidedTrue V a q) :
    DecidedTrue V a q' := fun p hp => (hd p hp).elim (h p) id

/-! ## An old node in a larger arena -/

section Pre

variable {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}

theorem wArena_old (pre : a.nodes.val <+: a'.nodes.val) {i : Nat} (hi : i < a.nodes.val.length) :
    (wArena a')[i]? = (wArena a)[i]? := by
  obtain ⟨t, ht⟩ := pre
  simp only [wArena, List.getElem?_map, ← ht, List.getElem?_append_left hi]

theorem wArena_pre (pre : a.nodes.val <+: a'.nodes.val) : wArena a <+: wArena a' := by
  obtain ⟨t, ht⟩ := pre
  exact ⟨t.map ofExtractedLeaf, by simp [wArena, ← ht]⟩

theorem absArena_pre (pre : a.nodes.val <+: a'.nodes.val) : absArena a <+: absArena a' := by
  obtain ⟨t, ht⟩ := pre
  exact ⟨t.map BeamcProofs.SsaSym.Ext.absNode, by simp [absArena, ← ht]⟩

/-- What an old node reaches in the larger arena, it reaches in the old one. -/
theorem reaches_pre (pre : a.nodes.val <+: a'.nodes.val) (k : KidsIn a)
    (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE) {r z : Nat} (hr : r < a.nodes.val.length)
    (h : BeamcProofs.CertCheck.Live.Reaches (wArena a') r z) :
    (z < a.nodes.val.length ∧ BeamcProofs.CertCheck.Live.Reaches (wArena a) r z) ∨
      (wArena a')[z]? = none := by
  induction h with
  | refl => exact .inl ⟨hr, Relation.ReflTransGen.refl⟩
  | tail _ hk ih =>
    obtain ⟨w, hw, hv, kk, hkk, rfl⟩ := hk
    rcases ih with ⟨hb, rb⟩ | hnone
    · rw [wArena_old pre hb] at hw
      by_cases hn : kk = ssa_sym.sym.NONE
      · right
        subst hn
        simp only [wArena, List.getElem?_map, Option.map_eq_none_iff]
        apply List.getElem?_eq_none
        have := BeamcProofs.SsaSym.Ext.none_val
        simp only [BeamcProofs.SsaSym.W.u] at *
        omega
      · have lt := k _ w hw kk hkk hn
        exact .inl ⟨by simp only [BeamcProofs.SsaSym.W.u]; omega,
          Relation.ReflTransGen.tail rb ⟨w, hw, hv, kk, hkk, rfl⟩⟩
    · rw [hnone] at hw; cases hw

/-- **The epoch's comparisons survive growth**: the literals are old nodes, so what they reach is old too
(`reaches_pre`), and the longer valuation keeps the words there. -/
theorem TermCmpRun.extend {names : List String} {q : certcheck_mach.path_check.P} {floor ep : Std.U32}
    {E E' : WEnv} {ρ ρ' : Nat → BitVec 64} (h : TermCmpRun names q floor ep a E ρ)
    (pre : a.nodes.val <+: a'.nodes.val) (k : KidsIn a)
    (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE) (hv : E'.view = E.view)
    (old : ∀ x, x < a.nodes.val.length ∨ a'.nodes.val.length ≤ x → ρ' x = ρ x)
    (below : ∀ lit, EpochLit q ep lit → lit.val < a.nodes.val.length) :
    TermCmpRun names q floor ep a' E' ρ' := by
  intro lit i kk x y e n b hl hr hn hk hb he hw hf hle va vb ra rb
  rcases reaches_pre pre k bd (below lit hl) hr with ⟨il, r⟩ | hnone
  swap
  · rw [hnone] at hn; cases hn
  rw [wArena_old pre il] at hn
  have kid : ∀ c ∈ BeamcProofs.CertCheck.EvalStable.kidsW (.Opaque kk x y), ρ' c.val = ρ c.val := by
    intro c hc
    refine old _ ?_
    by_cases hcn : c = ssa_sym.sym.NONE
    · right
      rw [hcn, BeamcProofs.SsaSym.Ext.none_val]
      exact bd
    · left
      exact Nat.lt_trans (k i _ hn c hc hcn) il
  rw [hv, kid x (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])] at ra
  rw [hv, kid y (by simp [BeamcProofs.CertCheck.EvalStable.kidsW])] at rb
  rw [old i (.inl il)]
  exact h lit i kk x y e n b hl r hn hk hb he hw hf hle va vb ra rb

end Pre

/-- `TermCmpRun` reads the record only through `lit_at`. -/
theorem TermCmpRun.record {names : List String} {q q' : certcheck_mach.path_check.P} {floor ep : Std.U32}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {ρ : Nat → BitVec 64} (ha : q'.lit_at = q.lit_at)
    (h : TermCmpRun names q floor ep a E ρ) : TermCmpRun names q' floor ep a E ρ :=
  fun lit i k x y e n b ⟨st, pol, hm⟩ => h lit i k x y e n b ⟨st, pol, by rw [← ha]; exact hm⟩

/-- Where every comparison node has the contract, those the epoch's literals read have it: the epochs
from the floor on opened with the view. -/
theorem TermCmpRun.of_true {names : List String} {q : certcheck_mach.path_check.P} {floor ep : Std.U32}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {ρ : Nat → BitVec 64}
    (h : BeamcProofs.RouteB.E2.TermCmp.CmpTrue names (wArena a) E ρ)
    (hv : ∀ e, floor.val ≤ e → e ≤ ep.val → E.memAt.view e = E.view) : TermCmpRun names q floor ep a E ρ :=
  fun _ i k x y e n b _ _ hn hk hb he hw h1 h2 => h i k x y e n b hn hk hb he hw (hv e h1 h2)

/-! ## What the invariant reads of the record -/

/-- `EpochOk` reads the record only through its literals, `gc_epochs`, `alive` and `lit_tuples`. -/
theorem EpochOk.lits {S f V a} {q q' : certcheck_mach.path_check.P} {ep : Std.U32}
    (hb : q'.bars = q.bars) (hl : q'.lits = q.lits) (ha : q'.lit_at = q.lit_at)
    (he : q'.lits_ep = q.lits_ep) (hv : q'.alive = q.alive) (hg : q'.gc_epochs = q.gc_epochs)
    (hlt : q'.lit_tuples = q.lit_tuples) (h : EpochOk S f V a q ep) :
    EpochOk S f V a q' ep := by
  have sameL : certcheck_mach.path_check.lits_at q' ep = certcheck_mach.path_check.lits_at q ep := by
    simp only [certcheck_mach.path_check.lits_at, hl, he]
  obtain ⟨Ew, ρ, pv, hep, vs, es, al, lts, inner, cmp, ltOk, pb⟩ := h
  refine ⟨Ew, ρ, pv, hep, vs, by rw [hg]; exact es, al.record hv, fun now hn => lts now (by rw [← sameL]; exact hn),
    fun st l p e2 => inner st l p (by rw [← ha]; exact e2),
    fun floor hf => (cmp floor (by rw [← hg]; exact hf)).record ha,
    by rw [LitTuplesOk, hlt]; exact ltOk, ?_⟩
  intro cond v hv' hl' hq t w hvn
  have sameQ : certcheck_mach.path_check.is_prim_query_bar q' cond ep =
      certcheck_mach.path_check.is_prim_query_bar q cond ep := by
    simp only [certcheck_mach.path_check.is_prim_query_bar,
      certcheck_mach.path_check.is_prim_query_bar_loop,
      certcheck_mach.path_check.is_prim_query_bar_loop.body, hb]
  exact pb cond v hv' hl' (by rwa [← sameQ]) t w hvn

/-- **`Ok` when a step has recorded src decisions**, each of them true (`NewDec`). -/
theorem Ok.dec {S f V a} {q q' : certcheck_mach.path_check.P} (hl : q'.lits = q.lits)
    (ha : (q'.gc_epochs, q'.lit_at, q'.lits_ep, q'.bars, q'.next_bar, q'.alive, q'.lit_tuples) =
      (q.gc_epochs, q.lit_at, q.lits_ep, q.bars, q.next_bar, q.alive, q.lit_tuples))
    (hd : NewDec (absArena a) V q q') (h : Ok S f V a q) : Ok S f V a q' := by
  obtain ⟨hg, ha'⟩ := Prod.mk.inj ha
  obtain ⟨ha, ha'⟩ := Prod.mk.inj ha'
  obtain ⟨he, ha'⟩ := Prod.mk.inj ha'
  obtain ⟨hb, ha'⟩ := Prod.mk.inj ha'
  obtain ⟨hn, ha'⟩ := Prod.mk.inj ha'
  obtain ⟨hv, hlt⟩ := Prod.mk.inj ha'
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.dec hd, fun step0 lit0 pol0 ep e bn =>
    EpochOk.lits hb hl ha he hv hg hlt ?_⟩
  refine h.2.2.2.2 step0 lit0 pol0 ep ?_ ?_
  · rw [← e]
    simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
      certcheck_mach.path_check.lit_ep_of_loop.body, ha]
  · rw [← bn]
    simp only [certcheck_mach.path_check.before_next_bar, hb, hn]

/-- `Ok` reads the walk state only through `lits`, `decided`, `gc_epochs`, `lit_at`, `lits_ep`, `bars`,
`next_bar`, `alive` and `lit_tuples`. -/
theorem Ok.lits {S f V a} {q q' : certcheck_mach.path_check.P} (hl : q'.lits = q.lits)
    (ha : (q'.decided, q'.gc_epochs, q'.lit_at, q'.lits_ep, q'.bars, q'.next_bar, q'.alive, q'.lit_tuples) =
      (q.decided, q.gc_epochs, q.lit_at, q.lits_ep, q.bars, q.next_bar, q.alive, q.lit_tuples)) (h : Ok S f V a q) :
    Ok S f V a q' :=
  Ok.dec hl (Prod.mk.inj ha).2 (NewDec.of_eq (Prod.mk.inj ha).1) h

/-- **`switch_small_range_taken` frame + soundness** (mirrors `jframe_forall'` + `justOk_forall'`):
an accepted range-taken step grows the arena by word nodes only, keeps `Ok`, and proves the first
matching `Small(sv)` case in `cases` carries the same `(target, args)` as `cases[a]`. -/
def SwRangeOk (S : Nat → Prop) (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env) : Prop :=
  ∀ (ar : BeamcCore.Opt.ssa_sym.sym.Arena) ps px d (vsym : Std.U32)
    (cases : Slice BeamcCore.Opt.ssa.SwitchCase) (a : Std.Usize) work ar' work',
    certcheck_mach.path_check.switch_small_range_taken ar ps px d vsym cases a work = ok (true, ar', work') →
    ar'.overflow = false → (absArena ar').length < BeamcProofs.SsaSym.NONE →
    absArena ar <+: absArena ar' ∧ ((absArena ar).WF → (absArena ar').WF) ∧ ar.overflow = false ∧
    (KidsIn ar' ∧ ArenaWF ar' ∧ LitsIn S ar' → ∀ q, Ok S f V ar q → Ok S f V ar' q) ∧
    (Ok S f V ar' ps →
      (BeamcProofs.SsaSym.laneOf f (absArena ar') vsym.val).map BeamcProofs.SsaSym.valTypeCode =
        some (BeamcProofs.SsaSym.valTypeCode .Term) →
      ∀ vval, BeamcProofs.SsaSym.denote (absArena ar') V vsym.val = some vval →
        ∃ sv : Std.I64, vval = .int sv.val ∧
          ∃ j' : Nat, ∃ hj' : j' < cases.val.length, ∃ ha : a.val < cases.val.length,
            (cases.val[j']'hj').key = .Small sv ∧
            (∀ i (hi : i < j'), (cases.val[i]'(Nat.lt_trans hi hj')).key ≠ .Small sv) ∧
            (cases.val[j']'hj').target = (cases.val[a.val]'ha).target ∧
            (cases.val[j']'hj').args = (cases.val[a.val]'ha).args)

end BeamcProofs.RouteB.Cut.Word
