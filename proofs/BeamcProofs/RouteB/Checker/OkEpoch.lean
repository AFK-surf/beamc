import BeamcProofs.RouteB.Checker.EpochOk
import BeamcProofs.RouteB.Checker.SrcSilent
import BeamcProofs.CertCheck.CutInv

/-!
# `Ok` epoch by epoch (EVENT-STEP; LV)

`Ok` (`RunOk.lean`) asks, for the epoch of every recorded target literal that precedes the next
unpaired barrier, for a valuation of that epoch. The cut walk's invariant holds only the current
epoch's valuation, and the src walk's record is the path's last one, with literals of epochs the run
has not reached. So the invariant carries `OkBelow`: `Ok`'s clause for the epochs already completed.
At a barrier the current epoch is the barrier's, every admitted epoch is a completed one or it, and
`ok_of_below` gives `Ok`; what the current epoch's valuation gives is `epochOk_of_coh`.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.RouteB.Cut.Word

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym (Env EnvTyped denote laneOf valLane)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.RouteB.Checker.MachInv (wArena ofExtractedLeaf PathVal)
open BeamcProofs.CertCheck.LiveStep (ReachL)

variable {f : BeamcCore.Opt.ssa.SsaFunction} {V : Env} {a a' : BeamcCore.Opt.ssa_sym.sym.Arena}
  {S : Nat → Prop}

/-- **`Ok` at a barrier**: the next unpaired barrier's epoch is the current one, and the epochs before
it are completed. -/
theorem ok_of_below {q : certcheck_mach.path_check.P} {bar : certcheck_mach.path_check.Bar}
    (hb : q.bars.val[q.next_bar.val]? = some bar) (h : OkBelow S f V a q bar.epoch.val)
    (cur : EpochOk S f V a q bar.epoch) : Ok S f V a q := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun step0 lit0 pol0 ep e bn => ?_⟩
  have le : ep.val ≤ bar.epoch.val := by
    unfold certcheck_mach.path_check.before_next_bar at bn
    obtain ⟨lt, hbe⟩ := List.getElem?_eq_some_iff.mp hb
    dsimp only at bn
    split at bn
    · rename_i hge
      exfalso
      have hge' : q.bars.val.length ≤ q.next_bar.val := hge
      omega
    · obtain ⟨b, hbi, bn⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp bn
      obtain ⟨_, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbi
      have := Result.ok_injective bn
      rw [hbe] at this
      simpa using this
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact h.2.2.2.2 step0 lit0 pol0 ep e lt
  · obtain rfl : ep = bar.epoch := UScalar.eq_of_val_eq eq
    exact cur

/-- Completed epochs stay completed when the current epoch is added to them. -/
theorem OkBelow.succ {q : certcheck_mach.path_check.P} {ep : Std.U32}
    (h : OkBelow S f V a q ep.val) (cur : EpochOk S f V a q ep) : OkBelow S f V a q (ep.val + 1) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun step0 lit0 pol0 ep' e lt => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with lt | eq
  · exact h.2.2.2.2 step0 lit0 pol0 ep' e lt
  · obtain rfl : ep' = ep := UScalar.eq_of_val_eq eq
    exact cur

theorem OkBelow.lits {q q' : certcheck_mach.path_check.P} {e : Nat} (hb : q'.bars = q.bars)
    (hl : q'.lits = q.lits)
    (ha : q'.lit_at = q.lit_at) (he : q'.lits_ep = q.lits_ep) (hv : q'.alive = q.alive)
    (hg : q'.gc_epochs = q.gc_epochs) (hlt : q'.lit_tuples = q.lit_tuples) (hd : q'.decided = q.decided)
    (h : OkBelow S f V a q e) :
    OkBelow S f V a q' e := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.dec (BeamcProofs.SsaSym.Ext.NewDec.of_eq hd),
    fun step0 lit0 pol0 ep e1 lt => EpochOk.lits hb hl ha he hv hg hlt ?_⟩
  refine h.2.2.2.2 step0 lit0 pol0 ep ?_ lt
  rw [← e1]
  simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
    certcheck_mach.path_check.lit_ep_of_loop.body, ha]

/-! ## Growth of the arena -/

theorem LiveSub.pre (pre : a.nodes.val <+: a'.nodes.val) (k : KidsIn a)
    (bd : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE) {E : WEnv} {r : Std.U32}
    (hr : r.val < a.nodes.val.length) (h : LiveSub E a r) :
    LiveSub (extEnv E a.nodes.val.length) a' r := by
  intro z hz hzv
  rcases reaches_pre pre k bd hr hz with ⟨zl, rz⟩ | hn
  · rw [wArena_old pre zl] at hzv
    exact ⟨h z rz hzv, zl⟩
  · rw [hn] at hzv; cases hzv

/-- **One epoch's clause survives any growth of the arena**, by words and value nodes alike: the new
nodes are not live and mean nothing yet. -/
theorem EpochOk.extend {q : certcheck_mach.path_check.P} {ep : Std.U32}
    (pre : a.nodes.val <+: a'.nodes.val) (kids : KidsIn a) (kids' : KidsIn a') (wf' : ArenaWF a')
    (typed : BeamcProofs.SsaSym.TypedOps f (absArena a')) (envT : EnvTyped f V)
    (h : EpochOk S f V a q ep) : EpochOk S f V a' q ep := by
  obtain ⟨Ew, ρ, pv, hep, vs, es, al, lts, inner, cmp, ltOk, pb⟩ := h
  have hn : (wArena a).length = a.nodes.val.length := by simp [wArena]
  have bdw : (wArena a').length ≤ 4294967295 := by simpa [wArena] using wf'.2
  have pv' := PathVal.extend (wArena_pre pre) bdw kids' pv
  rw [hn] at pv'
  have hold : ∀ x, x < a.nodes.val.length →
      extV (wArena a') Ew ρ a.nodes.val.length x = ρ x := fun x hx => extV_old (.inl hx)
  have len := pre.length_le
  have bdN : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE := wf'.2
  have flag : ∀ {l : Nat}, l < a.nodes.val.length → LitFlag (wArena a) ρ l →
      LitFlag (wArena a') (extV (wArena a') Ew ρ a.nodes.val.length) l := fun hl =>
    LitFlag.grow (wArena_pre pre) bdw kids' (fun x hx => extV_old (by rwa [hn] at hx)) (by rw [hn]; exact hl)
  have absP := absArena_pre pre
  refine ⟨extEnv Ew a.nodes.val.length, extV (wArena a') Ew ρ a.nodes.val.length, pv', hep,
    ⟨fun i t v hv => ?_, typed, BeamcProofs.SsaSym.denoteTyped_of_envTyped envT typed wf'.1⟩,
    (es.keep rfl rfl rfl rfl (fun n w h => congrArg some (getD_of_some h))),
    al.grow len (fun _ h hi => ⟨h, hi⟩),
    fun now hn => ?_, fun st l p e2 => ?_,
    fun floor hf => (cmp floor hf).extend pre kids bdN rfl
      (fun x hx => extV_old (hx.imp id fun hx => by simpa [wArena] using hx))
      fun l hl => by obtain ⟨st, p, hm⟩ := hl; exact (inner st l p hm).2.2.1,
    ltOk,
    fun cond v hv hlv hq t w hvn => by
      obtain ⟨hlv0, hc⟩ := hlv
      have hvn' : Ew.valNode cond.val = some (t, w) := by
        simpa [extEnv, restrictEnv, hc] using hvn
      obtain ⟨tl, htl⟩ := pre
      have hv0 : a.nodes.val[cond.val]? = some (.Val v) := by
        rw [← htl, List.getElem?_append_left hc] at hv; exact hv
      exact pb cond v hv0 hlv0 hq t w hvn'⟩
  · change (if i < a.nodes.val.length then Ew.valNode i else none) = some (t, v) at hv
    split at hv
    · rename_i il
      have il' : i < (absArena a).length := by simpa [absArena] using il
      have same : a'.nodes.val[i]? = a.nodes.val[i]? := by
        obtain ⟨t, ht⟩ := pre; rw [← ht, List.getElem?_append_left il]
      obtain ⟨hl, hf, hnf⟩ := vs.sem i t v hv
      refine ⟨hl, fun e => ?_, fun e => ?_⟩
      · rw [same] at e
        obtain ⟨b, hb, hd⟩ := hf e
        exact ⟨b, hb, by rw [BeamcProofs.SsaSym.denoteFails_prefix V absP il']; exact hd⟩
      · rw [same] at e
        rcases hnf e with hd | ⟨ht, hw, ⟨u, hu, hnl⟩ | ⟨k, hk, hnf'⟩⟩
        · left; rw [BeamcProofs.SsaSym.denote_prefix V absP i il']; exact hd
        · right; exact ⟨ht, hw, .inl ⟨u, by rwa [same], hnl⟩⟩
        · right; exact ⟨ht, hw, .inr ⟨k, by rwa [same], hnf'⟩⟩
    · cases hv
  · obtain ⟨lt, ll, lslt, lf⟩ := lts now hn
    exact ⟨BeamcProofs.RouteB.Checker.MachInv.LitsTrue.extend lt lslt hold,
      fun p hp => LiveSub.pre pre kids bdN (lslt p hp) (ll p hp),
      fun p hp => Nat.lt_of_lt_of_le (lslt p hp) len, fun p hp => flag (lslt p hp) (lf p hp)⟩
  obtain ⟨l1, ls, litlt, lf⟩ := inner st l p e2
  refine ⟨?_, LiveSub.pre pre kids bdN litlt ls, Nat.lt_of_lt_of_le litlt len, flag litlt lf⟩
  unfold LitTrue; rw [hold _ litlt]; exact l1

theorem OkBelow.extend {q : certcheck_mach.path_check.P} {e : Nat}
    (pre : a.nodes.val <+: a'.nodes.val) (kids' : KidsIn a') (wf' : ArenaWF a')
    (lin' : LitsIn S a')
    (typed : BeamcProofs.SsaSym.TypedOps f (absArena a')) (envT : EnvTyped f V)
    (h : OkBelow S f V a q e) : OkBelow S f V a' q e :=
  ⟨kids', wf', lin', h.2.2.2.1.prefix (absArena_pre pre), fun step0 lit0 pol0 ep e1 lt =>
    EpochOk.extend pre h.1 kids' wf' typed envT (h.2.2.2.2 step0 lit0 pol0 ep e1 lt)⟩

/-! ## The current epoch -/

/-- A represented value's lane is the one it is represented at. -/
theorem lane_of_laneRepr {h : BeamcProofs.Sim.HeapView} {t : BeamcCore.Opt.ssa.ValType} {w : BitVec 64}
    {v : BeamcProofs.Spec.FullVal} (r : BeamcProofs.Sim.LaneRepr h t w v)
    (term : t = .Term → valLane v = .Term) : t = valLane v := by
  cases t with
  | Term => exact (term rfl).symm
  | I64 => simp only [BeamcProofs.Sim.LaneRepr] at r; subst r; rfl
  | F64 => simp only [BeamcProofs.Sim.LaneRepr] at r; subst r; rfl
  | Bool =>
    simp only [BeamcProofs.Sim.LaneRepr] at r
    rcases r with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  | RawHeapPtr => exact r.elim

open Classical in
/-- **The walk's coherent valuation `(E, ρ)` of the tgt arena `a`, at an arena `a'` that extends it**: the old nodes
keep their words, and the environment, its view, epoch and memory kept, carries what the word rules ask of an epoch.
The premises are `epochOk_of_coh`'s. -/
theorem coh_extend {q : certcheck_mach.path_check.P} {ep : Std.U32} {E : WEnv} {ρ : Nat → BitVec 64}
    {lits : certcheck_word.Lits} (pre : a.nodes.val <+: a'.nodes.val) (kids : KidsIn a)
    (kids' : KidsIn a') (wf' : ArenaWF a') (typed : BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (envT : EnvTyped f V) (pv : PathVal (wArena a) E ρ) (hep : E.epoch = ep.val)
    (link : ∀ i t v, i < a.nodes.val.length → E.valNode i = some (t, v) →
      denote (absArena a') V i = some v ∨ BeamcProofs.RouteB.Cut.Word.DeadRaw a' V i t v)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr E.view .Term w v → valLane v = .Term)
    (lt : LitsTrue ρ lits) (live : ∀ p ∈ lits.v.val, LiveSub E a p.1)
    (below : ∀ p ∈ lits.v.val, p.1.val < a.nodes.val.length)
    (es : EnvSide S V E) (al : AliveLive a q ep E)
    {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState}
    (fv : BeamcProofs.RouteB.Checker.MachInv.FlagsVal (wArena a) ρ φ) :
    ∃ (E' : WEnv) (ρ' : Nat → BitVec 64), PathVal (wArena a') E' ρ' ∧ E'.epoch = ep.val ∧ ValSem f V a' E' ∧
      EnvSide S V E' ∧ AliveLive a' q ep E' ∧
      (∀ p ∈ lits.v.val, LitTrue ρ' p.1.val p.2 ∧ LiveSub E' a' p.1 ∧ p.1.val < a'.nodes.val.length ∧
        LitFlag (wArena a') ρ' p.1.val) ∧
      (∀ x < a.nodes.val.length, ρ' x = ρ x) ∧ E'.view = E.view ∧ E'.memAt = E.memAt ∧
      (∀ r w, E.csr r = some w → E'.csr r = some w) ∧ E'.spEntry = E.spEntry ∧ E'.ctx = E.ctx ∧
      (∀ x, a'.nodes.val.length ≤ x → ρ' x = ρ x) ∧
      (∀ n w, E.literal n = some w → E'.literal n = some w) ∧
      (∀ i, E'.live i ↔ E.live i ∧ i < a.nodes.val.length) ∧
      (∀ i t w, E'.valNode i = some (t, w) → i < a.nodes.val.length ∧ E.valNode i = some (t, w)) := by
  have hn : (wArena a).length = a.nodes.val.length := by simp [wArena]
  have bdw : (wArena a').length ≤ 4294967295 := by simpa [wArena] using wf'.2
  have pv' := PathVal.extend (wArena_pre pre) bdw kids' pv
  rw [hn] at pv'
  have hold : ∀ x, x < a.nodes.val.length →
      extV (wArena a') E ρ a.nodes.val.length x = ρ x := fun x hx => extV_old (.inl hx)
  have len := pre.length_le
  have bdN : a'.nodes.val.length ≤ BeamcProofs.SsaSym.NONE := wf'.2
  -- the environment, its meanings kept at the live value nodes only, at the epoch asked for
  let E' : WEnv := { extEnv E a.nodes.val.length with
    epoch := ep.val
    valNode := fun i => if (extEnv E a.nodes.val.length).live i ∧
      ((wArena a')[i]?.any isValueNode) = true then (extEnv E a.nodes.val.length).valNode i else none }
  have pvE : PathVal (wArena a') E' (extV (wArena a') E ρ a.nodes.val.length) := by
    refine ⟨fun i hl hv => ?_, pv'.imm, pv'.fresh, pv'.spEntry, pv'.ctx, pv'.csr, pv'.callRet,
      pv'.callExc, pv'.literal, pv'.xentry, pv'.xret, pv'.primDesc, pv'.add, pv'.sub, pv'.band,
      pv'.bor, pv'.bxor, pv'.mul, pv'.shift, pv'.load, pv'.setCC, pv'.opaqueOp, pv'.loadNarrow⟩
    obtain ⟨t, v, h1, h2⟩ := pv'.value i hl hv
    exact ⟨t, v, by show (if _ then _ else _) = _; rw [if_pos ⟨hl, hv⟩]; exact h1, h2⟩
  have liveE : ∀ {r : Std.U32}, LiveSub (extEnv E a.nodes.val.length) a' r → LiveSub E' a' r :=
    fun h => h
  have one : ∀ p ∈ lits.v.val, LitTrue (extV (wArena a') E ρ a.nodes.val.length) p.1.val p.2 ∧
      LiveSub E' a' p.1 ∧ p.1.val < a'.nodes.val.length ∧
        LitFlag (wArena a') (extV (wArena a') E ρ a.nodes.val.length) p.1.val := by
    intro p hp
    refine ⟨?_, liveE (LiveSub.pre pre kids bdN (below p hp) (live p hp)),
      Nat.lt_of_lt_of_le (below p hp) len,
      LitFlag.grow (wArena_pre pre) bdw kids' (fun x hx => extV_old (by rwa [hn] at hx))
        (by rw [hn]; exact below p hp) (litFlag_of_flagsVal fv _)⟩
    unfold LitTrue; rw [hold _ (below p hp)]; exact lt p hp
  refine ⟨E', _, pvE, rfl, ⟨fun i t v hv => ?_, typed,
    BeamcProofs.SsaSym.denoteTyped_of_envTyped envT typed wf'.1⟩, ?_,
    al.grow len (fun _ h hi => ⟨h, hi⟩), one, hold, rfl, rfl,
    fun _ _ h => congrArg some (getD_of_some h), rfl, rfl,
    fun x hx => extV_old (.inr (by simpa [wArena] using hx)),
    fun _ _ h => congrArg some (getD_of_some h),
    fun _ => Iff.rfl,
    fun i t w hvn => by
      have hv' : (if (extEnv E a.nodes.val.length).live i ∧ ((wArena a')[i]?.any isValueNode) = true then
          (extEnv E a.nodes.val.length).valNode i else none) = some (t, w) := hvn
      split at hv'
      · have h1' : (if i < a.nodes.val.length then E.valNode i else none) = some (t, w) := hv'
        split at h1'
        · exact ⟨‹_›, h1'⟩
        · cases h1'
      · cases hv'⟩
  · have hv' : (if (extEnv E a.nodes.val.length).live i ∧ ((wArena a')[i]?.any isValueNode) = true then
        (extEnv E a.nodes.val.length).valNode i else none) = some (t, v) := hv
    split at hv'
    · rename_i hc
      obtain ⟨t1, v1, h1, h2⟩ := pv'.value i hc.1 hc.2
      rw [h1] at hv'
      cases hv'
      have h1' : (if i < a.nodes.val.length then E.valNode i else none) = some (t, v) := h1
      split at h1'
      · rename_i il
        have hd := link i t v il h1'
        refine ⟨lane_of_laneRepr h2 (fun e => termL _ _ (e ▸ h2)), fun ⟨o, x, y, hf⟩ => ?_, fun _ => hd⟩
        exfalso
        rcases hd with hd | ⟨-, -, ⟨u, hu, -⟩ | ⟨k, hk, -⟩⟩
        · have hg : (absArena a')[i]? = some (.fails o.val x.val y.val) := by
            simp [absArena, hf, BeamcProofs.SsaSym.Ext.absNode]
          rw [BeamcProofs.SsaSym.Ext.denote_fails_node hg] at hd
          cases hd
        · rw [hf] at hu; cases hu
        · rw [hf] at hk; cases hk
      · cases h1'
    · cases hv'
  · -- the view, the epoch asked for (`hep`), its memory; every known literal word kept
    refine EnvSide.keep es rfl ?_ rfl rfl (fun n w h => congrArg some (getD_of_some h))
    exact hep.symm

/-- **The current epoch's clause, from the walk's coherent valuation** `(E, ρ)` of the tgt arena `a`,
at the src arena `a'` that extends it. `link`: the value nodes' tgt meanings are their src denotations
(`ValLinkV`); `lits`: the walk's literals, which include the epoch's (`now`, `at_`); `termL`: a value
represented as a term has the term lane; `es` / `al`: the environment's side facts and the epoch's
alive leaves (named premises until the walk's valuation carries them); `fv`: `Coh.fv`; `tv`: the walk's
comparison nodes (CMPMEM-COH). -/
theorem epochOk_of_coh {q : certcheck_mach.path_check.P} {ep : Std.U32} {E : WEnv} {ρ : Nat → BitVec 64}
    {lits : certcheck_word.Lits} (pre : a.nodes.val <+: a'.nodes.val) (kids : KidsIn a)
    (kids' : KidsIn a') (wf' : ArenaWF a') (typed : BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (envT : EnvTyped f V) (pv : PathVal (wArena a) E ρ) (hep : E.epoch = ep.val)
    (link : ∀ i t v, i < a.nodes.val.length → E.valNode i = some (t, v) →
      denote (absArena a') V i = some v ∨ BeamcProofs.RouteB.Cut.Word.DeadRaw a' V i t v)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr E.view .Term w v → valLane v = .Term)
    (lt : LitsTrue ρ lits) (live : ∀ p ∈ lits.v.val, LiveSub E a p.1)
    (below : ∀ p ∈ lits.v.val, p.1.val < a.nodes.val.length)
    (now : ∀ now, certcheck_mach.path_check.lits_at q ep = ok now → ∀ p ∈ now.v.val, p ∈ lits.v.val)
    (at_ : ∀ step lit pol, (step, lit, pol, ep) ∈ q.lit_at.val → (lit, pol) ∈ lits.v.val)
    (es : EnvSpan S V q.gc_epochs.val E) (al : AliveLive a q ep E)
    {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState}
    (fv : BeamcProofs.RouteB.Checker.MachInv.FlagsVal (wArena a) ρ φ)
    (tv : BeamcProofs.RouteB.E2.TermCmp.TermCmpVal (wArena a) E ρ)
    (ltTuples : LitTuplesOk V q)
    (pb : PrimBoolRun q ep a E) : EpochOk S f V a' q ep := by
  obtain ⟨E', ρ', pv', hep', vs, es', al', one, old, view', mem', -, -, -, oldN, -, hlvE', hvnE'⟩ :=
    coh_extend pre kids kids' wf' typed envT pv hep link termL lt live below es.toEnvSide al fv
  exact ⟨E', ρ', pv', hep', vs, ⟨es', by rw [view', mem', hep', ← hep]; exact es.span⟩, al', fun nw hn =>
    ⟨fun p hp => (one p (now nw hn p hp)).1, fun p hp => (one p (now nw hn p hp)).2.1,
      fun p hp => (one p (now nw hn p hp)).2.2.1, fun p hp => (one p (now nw hn p hp)).2.2.2⟩,
    fun st l p e2 => one (l, p) (at_ st l p e2),
    fun floor hf => (TermCmpRun.of_true (BeamcProofs.RouteB.E2.TermCmp.cmpTrue_of_val tv es.cmp)
      (es.view_of_floor hep hf)).extend pre
      kids wf'.2 view' (fun x hx => hx.elim (old x) (oldN x))
      fun l hl => by obtain ⟨st, p, hm⟩ := hl; exact below (l, p) (at_ st l p hm),
    ltTuples,
    fun cond v hv hlv hq t w hvn => by
      obtain ⟨hlv0, hc⟩ := (hlvE' cond.val).mp hlv
      obtain ⟨_, hvn0⟩ := hvnE' cond.val t w hvn
      obtain ⟨tl, htl⟩ := pre
      have hv0 : a.nodes.val[cond.val]? = some (.Val v) := by
        rw [← htl, List.getElem?_append_left hc] at hv; exact hv
      exact pb cond v hv0 hlv0 hq t w hvn0⟩

open Classical in
/-- **`coh_extend` from the alive value nodes only**, as `epochOk_of_coh_val`. -/
theorem coh_extend_val {q : certcheck_mach.path_check.P} {ep : Std.U32} {E : WEnv} {ρ : Nat → BitVec 64}
    {lits : certcheck_word.Lits} (pre : a.nodes.val <+: a'.nodes.val) (kids : KidsIn a)
    (kids' : KidsIn a') (wf' : ArenaWF a') (typed : BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (envT : EnvTyped f V) (pv : PathVal (wArena a) E ρ) (hep : E.epoch = ep.val)
    (link : ∀ i t v, i < a.nodes.val.length → E.valNode i = some (t, v) →
      denote (absArena a') V i = some v ∨ BeamcProofs.RouteB.Cut.Word.DeadRaw a' V i t v)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr E.view .Term w v → valLane v = .Term)
    (lt : LitsTrue ρ lits) (live : ∀ p ∈ lits.v.val, LiveSub E a p.1)
    (below : ∀ p ∈ lits.v.val, p.1.val < a.nodes.val.length) (es : EnvSide S V E)
    (al : ∀ alv, certcheck_mach.path_check.alive_at q ep = ok alv → ∀ u ∈ alv.val,
      u.val < a.nodes.val.length ∧ (((wArena a)[u.val]?.any isValueNode) = true → E.live u.val))
    {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState}
    (fv : BeamcProofs.RouteB.Checker.MachInv.FlagsVal (wArena a) ρ φ) :
    ∃ (E' : WEnv) (ρ' : Nat → BitVec 64), PathVal (wArena a') E' ρ' ∧ E'.epoch = ep.val ∧ ValSem f V a' E' ∧
      EnvSide S V E' ∧ AliveLive a' q ep E' ∧
      (∀ p ∈ lits.v.val, LitTrue ρ' p.1.val p.2 ∧ LiveSub E' a' p.1 ∧ p.1.val < a'.nodes.val.length ∧
        LitFlag (wArena a') ρ' p.1.val) ∧
      (∀ x < a.nodes.val.length, ρ' x = ρ x) ∧ E'.view = E.view ∧ E'.memAt = E.memAt ∧
      (∀ r w, E.csr r = some w → E'.csr r = some w) ∧ E'.spEntry = E.spEntry ∧ E'.ctx = E.ctx ∧
      (∀ x, a'.nodes.val.length ≤ x → ρ' x = ρ x) ∧
      (∀ n w, E.literal n = some w → E'.literal n = some w) ∧
      (∀ i, ((wArena a)[i]?.any isValueNode) = true → (E'.live i ↔ E.live i ∧ i < a.nodes.val.length)) ∧
      (∀ i t w, E'.valNode i = some (t, w) → i < a.nodes.val.length ∧ E.valNode i = some (t, w)) := by
  let E1 : WEnv := { E with
    live := fun i => E.live i ∨ ¬ ((wArena a)[i]?.any isValueNode) = true }
  have pv1 : PathVal (wArena a) E1 ρ :=
    ⟨fun i hl hv => pv.value i (hl.resolve_right (fun h => h hv)) hv, pv.imm, pv.fresh, pv.spEntry,
      pv.ctx, pv.csr, pv.callRet, pv.callExc, pv.literal, pv.xentry, pv.xret, pv.primDesc, pv.add,
      pv.sub, pv.band, pv.bor, pv.bxor, pv.mul, pv.shift, pv.load, pv.setCC, pv.opaqueOp,
      pv.loadNarrow⟩
  obtain ⟨E', ρ', pv', hep', vs, es', al', one, old, view', mem', csr', spe', ctx', oldN, lit', hlvE', hvnE'⟩ :=
    coh_extend (E := E1) pre kids kids' wf' typed envT pv1 hep link termL lt
      (fun p hp z hz hv => .inl (live p hp z hz hv)) below (es.keep rfl rfl rfl rfl (fun _ _ h => h))
      (fun alv e u hu => ⟨(Classical.em _).imp ((al alv e u hu).2) id, (al alv e u hu).1⟩) fv
  refine ⟨E', ρ', pv', hep', vs, es', al', one, old, view', mem', csr', spe', ctx', oldN, lit',
    fun i hvn => ?_, hvnE'⟩
  rw [hlvE' i]
  exact ⟨fun ⟨h, hl⟩ => ⟨h.resolve_right (fun hx => hx hvn), hl⟩, fun ⟨h, hl⟩ => ⟨.inl h, hl⟩⟩

/-- **`epochOk_of_coh` from the alive value nodes only** (WORD-ALIVE): the walk's live set has value
nodes only after a collection, while `alive_at` also names an unpaired result's `Fresh` leaf. `live`
constrains nothing at a node that is not a value node (`PathVal.value`, `LiveSub`), so those are
added to it. -/
theorem epochOk_of_coh_val {q : certcheck_mach.path_check.P} {ep : Std.U32} {E : WEnv} {ρ : Nat → BitVec 64}
    {lits : certcheck_word.Lits} (pre : a.nodes.val <+: a'.nodes.val) (kids : KidsIn a)
    (kids' : KidsIn a') (wf' : ArenaWF a') (typed : BeamcProofs.SsaSym.TypedOps f (absArena a'))
    (envT : EnvTyped f V) (pv : PathVal (wArena a) E ρ) (hep : E.epoch = ep.val)
    (link : ∀ i t v, i < a.nodes.val.length → E.valNode i = some (t, v) →
      denote (absArena a') V i = some v ∨ BeamcProofs.RouteB.Cut.Word.DeadRaw a' V i t v)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr E.view .Term w v → valLane v = .Term)
    (lt : LitsTrue ρ lits) (live : ∀ p ∈ lits.v.val, LiveSub E a p.1)
    (below : ∀ p ∈ lits.v.val, p.1.val < a.nodes.val.length)
    (now : ∀ now, certcheck_mach.path_check.lits_at q ep = ok now → ∀ p ∈ now.v.val, p ∈ lits.v.val)
    (at_ : ∀ step lit pol, (step, lit, pol, ep) ∈ q.lit_at.val → (lit, pol) ∈ lits.v.val)
    (es : EnvSpan S V q.gc_epochs.val E)
    (al : ∀ alv, certcheck_mach.path_check.alive_at q ep = ok alv → ∀ u ∈ alv.val,
      u.val < a.nodes.val.length ∧ (((wArena a)[u.val]?.any isValueNode) = true → E.live u.val))
    {φ : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState}
    (fv : BeamcProofs.RouteB.Checker.MachInv.FlagsVal (wArena a) ρ φ)
    (tv : BeamcProofs.RouteB.E2.TermCmp.TermCmpVal (wArena a) E ρ)
    (ltTuples : LitTuplesOk V q)
    (pb : PrimBoolRun q ep a E) : EpochOk S f V a' q ep := by
  obtain ⟨E', ρ', pv', hep', vs, es', al', one, old, view', mem', -, -, -, oldN, -, hlvE', hvnE'⟩ :=
    coh_extend_val pre kids kids' wf' typed envT pv hep link termL lt live below es.toEnvSide al fv
  exact ⟨E', ρ', pv', hep', vs, ⟨es', by rw [view', mem', hep', ← hep]; exact es.span⟩, al', fun nw hn =>
    ⟨fun p hp => (one p (now nw hn p hp)).1, fun p hp => (one p (now nw hn p hp)).2.1,
      fun p hp => (one p (now nw hn p hp)).2.2.1, fun p hp => (one p (now nw hn p hp)).2.2.2⟩,
    fun st l p e2 => one (l, p) (at_ st l p e2),
    fun floor hf => (TermCmpRun.of_true (BeamcProofs.RouteB.E2.TermCmp.cmpTrue_of_val tv es.cmp)
      (es.view_of_floor hep hf)).extend pre
      kids wf'.2 view' (fun x hx => hx.elim (old x) (oldN x))
      fun l hl => by obtain ⟨st, p, hm⟩ := hl; exact below (l, p) (at_ st l p hm),
    ltTuples,
    fun cond v hv hlv hq t w hvn => by
      obtain ⟨hc, hvn0⟩ := hvnE' cond.val t w hvn
      obtain ⟨tl, htl⟩ := pre
      have hv0 : a.nodes.val[cond.val]? = some (.Val v) := by
        rw [← htl, List.getElem?_append_left hc] at hv; exact hv
      have hvalN : ((wArena a)[cond.val]?.any isValueNode) = true := by
        simp [wArena, hv0, ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
          ofExtracted, isValueNode]
      obtain ⟨hlv0, _⟩ := (hlvE' cond.val hvalN).mp hlv
      exact pb cond v hv0 hlv0 hq t w hvn0⟩

/-! ## `PrimBoolRun` from barrier result typing -/

/-- The admitted `PrimResult::Query` opcodes are `2` (`IsFunctionArity`), `8` (`HasMapFields`), and `49` (`NifStart`). -/
theorem is_query_prim_code_spec {code : Std.U32}
    (h : certcheck_mach.path_check.is_query_prim_code code = ok true) :
    code = 2#u32 ∨ code = 8#u32 ∨ code = 49#u32 := by
  unfold certcheck_mach.path_check.is_query_prim_code at h
  obtain ⟨o, ho, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases o with
  | none => cases Result.ok_injective h
  | some r =>
    have hok := BeamcProofs.SsaSym.Ext.prim_row_ok ho r rfl
    cases hr : r.result with
    | Query =>
      rcases hok.2.2 with ⟨hc, -⟩ | ⟨hc, -⟩ | ⟨-, hx, -⟩ | ⟨-, hx, -⟩ | ⟨-, hx, -⟩ | ⟨-, hx, -⟩ | ⟨-, hx, -⟩ | ⟨-, hx, -⟩ | ⟨-, hx, -⟩ | ⟨-, hx, -⟩ | ⟨-, hx, -⟩ | ⟨-, hx, -⟩ | ⟨hc, -⟩
      · exact .inl hc
      · exact .inr (.inl hc)
      · simp [hr] at hx
      · simp [hr] at hx
      · simp [hr] at hx
      · simp [hr] at hx
      · simp [hr] at hx
      · simp [hr] at hx
      · simp [hr] at hx
      · simp [hr] at hx
      · simp [hr] at hx
      · simp [hr] at hx
      · exact .inr (.inr hc)
    | XRegs _ =>
      dsimp only at h
      rw [hr] at h
      exact absurd (Result.ok_injective h) (by decide)
    | XRegsTail =>
      dsimp only at h
      rw [hr] at h
      exact absurd (Result.ok_injective h) (by decide)

/-- What `bar_is_prim_query b cond ep = ok true` guarantees. -/
theorem bar_is_prim_query_spec {b : certcheck_mach.path_check.Bar} {cond ep : Std.U32}
    (h : certcheck_mach.path_check.bar_is_prim_query b cond ep = ok true) :
    b.op = certcheck_mach.path_check.B_PRIM ∧ b.epoch.val ≤ ep.val ∧
      b.results.val = [cond] ∧
      ∃ h0 : 0 < b.imm.val.length,
        UScalar.cast .U32 b.imm.val[0] = 2#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 8#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 49#u32 := by
  unfold certcheck_mach.path_check.bar_is_prim_query at h
  by_cases hop : b.op = certcheck_mach.path_check.B_PRIM
  swap; · simp [hop] at h
  simp only [hop, ↓reduceIte] at h
  by_cases hep : b.epoch ≤ ep
  swap; · simp [hep] at h
  simp only [hep, ↓reduceIte] at h
  have hep' : b.epoch.val ≤ ep.val := hep
  by_cases hlen : alloc.vec.Vec.len b.results = 1#usize
  swap; · simp [hlen] at h
  simp only [hlen, ↓reduceIte] at h
  have hlen' : b.results.val.length = 1 := by
    have := congrArg UScalar.val hlen
    simpa [alloc.vec.Vec.len] using this
  obtain ⟨r0, hr0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  by_cases hc : r0 = cond
  swap; · simp [hc] at h
  subst hc
  simp only [↓reduceIte] at h
  obtain ⟨empty, hempty, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases empty with
  | true => exact absurd (Result.ok_injective h) (by simp)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨im0, him0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨c, hc0, hq⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hc_eq := is_query_prim_code_spec hq
    have hc_val : UScalar.cast .U32 im0 = c := Result.ok_injective hc0
    obtain ⟨_, hr0_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hr0
    obtain ⟨h0, him0_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ him0
    have hres : b.results.val = [r0] := by
      cases hv : b.results.val with
      | nil => simp [hv] at hlen'
      | cons a tl =>
        cases tl with
        | nil =>
          simp [hv] at hr0_eq
          simp [hr0_eq]
        | cons _ _ => simp [hv] at hlen'
    exact ⟨hop, hep', hres, h0, by rw [show b.imm.val[0] = im0 by simpa using him0_eq.symm, hc_val]; exact hc_eq⟩

/-- What `is_prim_query_bar ps cond ep = ok true` guarantees. -/
theorem is_prim_query_bar_spec {ps : certcheck_mach.path_check.P} {cond ep : Std.U32}
    (h : certcheck_mach.path_check.is_prim_query_bar ps cond ep = ok true) :
    ∃ b ∈ ps.bars.val, b.op = certcheck_mach.path_check.B_PRIM ∧ b.epoch.val ≤ ep.val ∧
      b.results.val = [cond] ∧
      ∃ h0 : 0 < b.imm.val.length,
        UScalar.cast .U32 b.imm.val[0] = 2#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 8#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 49#u32 := by
  unfold certcheck_mach.path_check.is_prim_query_bar
    certcheck_mach.path_check.is_prim_query_bar_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun _ => True)
    (fun r => r = true → ∃ b ∈ ps.bars.val, b.op = certcheck_mach.path_check.B_PRIM ∧
      b.epoch.val ≤ ep.val ∧ b.results.val = [cond] ∧
      ∃ h0 : 0 < b.imm.val.length,
        UScalar.cast .U32 b.imm.val[0] = 2#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 8#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 49#u32)
    (fun _ _ _ _ => trivial) ?_ _ _ trivial h rfl
  intro i y _ step
  unfold certcheck_mach.path_check.is_prim_query_bar_loop.body at step
  by_cases hlt : i < alloc.vec.Vec.len ps.bars
  · simp only [hlt, ↓reduceIte] at step
    obtain ⟨b, hb, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    obtain ⟨b1, hb1, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
    cases b1 with
    | true =>
      simp only [↓reduceIte] at step
      have e := Result.ok_injective step
      simp only [ControlFlow.done.injEq] at e
      subst e
      obtain ⟨hlt', hb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb
      have hmem : b ∈ ps.bars.val := by
        rw [hb_eq]; exact List.getElem_mem hlt'
      exact fun _ => ⟨b, hmem, bar_is_prim_query_spec hb1⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at step
      obtain ⟨i2, -, step⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp step
      have e := Result.ok_injective step
      cases e
  · simp only [hlt, ↓reduceIte] at step
    have e := Result.ok_injective step
    simp only [ControlFlow.done.injEq] at e
    subst e
    intro hf; cases hf

/-- Derive `PrimBoolRun q ep a E` from `val_types[v] = .Bool` for every `B_PRIM` query barrier
whose single result is `Node.Val v`. -/
theorem primBoolRun_of_valTypes {q : certcheck_mach.path_check.P} {ep : Std.U32}
    {E : WEnv} {ρ : Nat → BitVec 64}
    (pre : a.nodes.val <+: a'.nodes.val)
    (pv : PathVal (wArena a) E ρ)
    (link : ∀ i t v, i < a.nodes.val.length → E.valNode i = some (t, v) →
      denote (absArena a') V i = some v ∨ BeamcProofs.RouteB.Cut.Word.DeadRaw a' V i t v)
    (noDeadVal : ∀ i t v, BeamcProofs.RouteB.Cut.Word.DeadRaw a' V i t v →
      E.valNode i = some (t, v) → ∀ u, a'.nodes.val[i]? ≠ some (.Val u))
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr E.view .Term w v → valLane v = .Term)
    (envT : EnvTyped f V)
    (hvt : ∀ (b : certcheck_mach.path_check.Bar) (cond v : Std.U32),
      b ∈ q.bars.val → b.op = certcheck_mach.path_check.B_PRIM → b.epoch.val ≤ ep.val →
      b.results.val = [cond] →
      (∃ h0 : 0 < b.imm.val.length,
        UScalar.cast .U32 b.imm.val[0] = 2#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 8#u32 ∨ UScalar.cast .U32 b.imm.val[0] = 49#u32) →
      a.nodes.val[cond.val]? = some (.Val v) →
      f.val_types.val[v.val]? = some .Bool) :
    PrimBoolRun q ep a E := by
  intro cond v hv hlv hq t w hvn
  have hc : cond.val < a.nodes.val.length := (List.getElem?_eq_some_iff.mp hv).1
  have hvalN : ((wArena a)[cond.val]?.any isValueNode) = true := by
    simp [wArena, hv, ofExtractedLeaf, BeamcProofs.RouteB.Checker.MachInv.decodeLeaf,
      ofExtracted, isValueNode]
  obtain ⟨t1, w1, hvn1, hr⟩ := pv.value cond.val hlv hvalN
  rw [hvn] at hvn1; cases hvn1
  have ht : t = valLane w := lane_of_laneRepr hr (fun e => termL _ _ (e ▸ hr))
  obtain ⟨tl, htl⟩ := pre
  have hv' : a'.nodes.val[cond.val]? = some (.Val v) := by
    rw [← htl, List.getElem?_append_left hc]; exact hv
  have hd : denote (absArena a') V cond.val = some w := by
    rcases link cond.val t w hc hvn with h | hdead
    · exact h
    · exact absurd hv' (noDeadVal cond.val t w hdead hvn v)
  have hdn : (absArena a')[cond.val]? = some (.val v.val) := by
    simp [absArena, hv', BeamcProofs.SsaSym.Ext.absNode]
  have hev : V.val v.val = some w := by
    rw [show denote (absArena a') V cond.val = V.val v.val by
      simp [denote, hdn]] at hd
    exact hd
  obtain ⟨b, hb, hop, hep, hres, himm⟩ := is_prim_query_bar_spec hq
  have hty := hvt b cond v hb hop hep hres himm hv
  have hlv' := envT.1 v.val .Bool w hty hev
  rw [ht, hlv'.1]

end BeamcProofs.RouteB.Cut.Word
