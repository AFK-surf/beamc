import BeamcProofs.RouteB.Checker.JustifiesOk
import BeamcProofs.RouteB.Checker.SideOf
import BeamcProofs.RouteB.Checker.WordRulesAll
import BeamcProofs.RouteB.Derive.DeriveSound

/-!
# An accepted src decision is the condition's value (DECIDE-SOUND (c); F-A)

`justifiesFails_ok : JustifiesFails V (Ok S f V)`, from the word rules (`word_rule_sound`) and the
DERIVE replay (`derive_decision_sound`), under the run invariant `Ok`. `justifies` accepts in three
branches: a constant (by evaluation), a word rule and a replay. The last two read one epoch, that of
a recorded target literal before the next unpaired barrier, so `Ok` has its `EpochOk`.

Both theorems conclude `CondIs`, which speaks of `WEnv.valNode`, and ask that the condition have a
value there. `JustifiesFails` knows only that the value layer gives it one, and `Ok` does not say
that `valNode` is defined where the value layer is. `fillVal` defines it there: nothing in `EpochOk`
but `PathVal.value` and `ValSem` reads `valNode`, and `PathVal.value` reads it at live nodes, where
it is defined already.
-/

namespace BeamcProofs.RouteB.Cut.Word

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W (WEnv)
open BeamcProofs.SsaSym (denote denoteFails valLane)
open BeamcProofs.SsaSym.Ext (absArena JustifiesFails)
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal)
open BeamcProofs.RouteB.Cut.Wexpand (SrcFreshNone WexpandSideAt wexpandSideAt_of)

/-! ## The value layer's nodes -/

/-- `denoteFails` speaks of `Fails` nodes only. -/
theorem fails_of_denoteFails {a : BeamcCore.Opt.ssa_sym.sym.Arena} {V : BeamcProofs.SsaSym.Env}
    {i : Nat} {b : Bool} (h : denoteFails (absArena a) V i = some b) :
    ∃ o x y, a.nodes.val[i]? = some (.Fails o x y) := by
  cases hn : a.nodes.val[i]? with
  | none =>
    unfold denoteFails at h
    simp [absArena, List.getElem?_map, hn] at h
  | some n =>
    cases n
    case Fails o x y => exact ⟨o, x, y, rfl⟩
    case Op o x y =>
      exfalso
      unfold denoteFails at h
      simp only [absArena, List.getElem?_map, hn, Option.map_some, BeamcProofs.SsaSym.Ext.absNode] at h
      by_cases ho : o.val = 14
      · rw [if_pos ho] at h; simp at h
      · rw [if_neg ho] at h; simp at h
    all_goals
      exfalso
      unfold denoteFails at h
      simp [absArena, List.getElem?_map, hn, BeamcProofs.SsaSym.Ext.absNode] at h

/-- `denote` gives a `Fails` node no value. -/
theorem not_fails_of_denote {a : BeamcCore.Opt.ssa_sym.sym.Arena} {V : BeamcProofs.SsaSym.Env}
    {i : Nat} {v : BeamcProofs.Spec.FullVal} (h : denote (absArena a) V i = some v) :
    ¬ ∃ o x y, a.nodes.val[i]? = some (.Fails o x y) := by
  rintro ⟨o, x, y, hn⟩
  unfold denote at h
  simp [absArena, List.getElem?_map, hn, BeamcProofs.SsaSym.Ext.absNode] at h

/-! ## `valNode` where the value layer is defined -/

/-- `E`, with `valNode` defined also where only the value layer gives a value. -/
def fillVal (V : BeamcProofs.SsaSym.Env) (a : BeamcCore.Opt.ssa_sym.sym.Arena) (E : WEnv) : WEnv :=
  { E with
    valNode := fun i =>
      match E.valNode i with
      | some x => some x
      | none =>
        match denoteFails (absArena a) V i with
        | some b => some (.Bool, .bool b)
        | none => (denote (absArena a) V i).map fun v => (valLane v, v) }

section Fill

variable {V : BeamcProofs.SsaSym.Env} {a : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv}

theorem fillVal_old {i : Nat} {x} (h : E.valNode i = some x) : (fillVal V a E).valNode i = some x := by
  simp only [fillVal, h]

theorem fillVal_isSome {i : Nat}
    (h : (denoteFails (absArena a) V i).isSome ∨ (denote (absArena a) V i).isSome) :
    ((fillVal V a E).valNode i).isSome := by
  simp only [fillVal]
  cases E.valNode i with
  | some x => rfl
  | none =>
    cases hf : denoteFails (absArena a) V i with
    | some b => rfl
    | none =>
      rw [hf] at h
      simpa using h

theorem fillVal_pathVal {ρ : Nat → BitVec 64} (h : PathVal (wArena a) E ρ) :
    PathVal (wArena a) (fillVal V a E) ρ :=
  { h with
    value := fun i hl hv => by
      obtain ⟨t, v, e, r⟩ := h.value i hl hv
      exact ⟨t, v, fillVal_old e, r⟩ }

theorem fillVal_valSem {f : BeamcCore.Opt.ssa.SsaFunction} (h : ValSem f V a E) :
    ValSem f V a (fillVal V a E) where
  sem i t v hv := by
    cases ho : E.valNode i with
    | some x =>
      rw [fillVal_old ho] at hv
      exact h.sem i t v (by rw [ho, hv])
    | none =>
      simp only [fillVal, ho] at hv
      cases hf : denoteFails (absArena a) V i with
      | some b =>
        simp only [hf, Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        exact ⟨rfl, fun _ => ⟨b, rfl, rfl⟩, fun hn => absurd (fails_of_denoteFails hf) hn⟩
      | none =>
        simp only [hf, Option.map_eq_some_iff, Prod.mk.injEq] at hv
        obtain ⟨w, hw, rfl, rfl⟩ := hv
        exact ⟨rfl, fun hn => absurd hn (not_fails_of_denote hw), fun _ => .inl hw⟩
  typed := h.typed
  denoteTyped := h.denoteTyped

end Fill

/-- What `CondIs` says in the value layer. -/
theorem CondIs.denote_eq {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena} {E : WEnv} {i : Nat} {holds : Bool} (h : CondIs E i holds)
    (vs : ValSem f V a E) :
    denoteFails (absArena a) V i = some holds ∨ denote (absArena a) V i = some (.bool holds) := by
  obtain ⟨-, hF, hD⟩ := vs.sem _ _ _ h
  by_cases hn : ∃ o x y, a.nodes.val[i]? = some (.Fails o x y)
  · obtain ⟨b, hb, e⟩ := hF hn
    cases hb
    exact .inl e
  · exact .inr ((hD hn).resolve_right fun ⟨he, _⟩ => by cases he)

/-! ## A rule's premises are recorded literals -/

/-- **`premises` reads the log**: every literal it collects is a recorded one of the epoch. -/
theorem premises_mem {ps : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {first count ep : Std.U32} {l : certcheck_word.Lits}
    (h : certcheck_mach.path_check.premises ps px first count ep = ok (some l)) :
    ∀ p ∈ l.v.val, ∃ step, (step, p.1, p.2, ep) ∈ ps.lit_at.val := by
  unfold certcheck_mach.path_check.premises at h
  peel_bind h as l0 with h0
  peel_bind h as i
  peel_bind h as i1
  peel_bind h as i2
  peel_bind h as ⟨l1, ok1⟩ with hl
  cases ok1 with
  | false => simp at h
  | true =>
  have e : l1 = l := by simpa using h
  subst e
  unfold certcheck_mach.path_check.premises_loop at hl
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun q : certcheck_word.Lits × Bool × Std.U32 =>
      ∀ p ∈ q.1.v.val, ∃ step, (step, p.1, p.2, ep) ∈ ps.lit_at.val)
    (fun r : certcheck_word.Lits × Bool =>
      ∀ p ∈ r.1.v.val, ∃ step, (step, p.1, p.2, ep) ∈ ps.lit_at.val) ?_ ?_ _ _ ?_ hl
  · rintro ⟨w, b, j⟩ ⟨w', b', j'⟩ inv hb
    unfold certcheck_mach.path_check.premises_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    swap
    · simp at hb
    split at hb
    swap
    · simp at hb
    peel_bind hb as i3
    peel_bind hb as i4
    peel_bind hb as wp
    peel_bind hb as ⟨l2, ok2⟩ with hm
    peel_bind hb as i5
    ok_inj hb
    obtain ⟨rfl, -, -⟩ := hb
    cases wp with
    | Fact _ => ok_inj hm; rw [← hm.1]; exact inv
    | Decided _ => ok_inj hm; rw [← hm.1]; exact inv
    | TgtLit step polarity =>
      dsimp only at hm
      peel_bind hm as o with ho
      cases o with
      | none => ok_inj hm; rw [← hm.1]; exact inv
      | some t =>
        obtain ⟨n, pol, lep⟩ := t
        change (if pol = polarity then _ else _) = _ at hm
        split at hm
        swap
        · ok_inj hm; rw [← hm.1]; exact inv
        split at hm
        swap
        · ok_inj hm; rw [← hm.1]; exact inv
        rename_i hep
        peel_bind hm as l3 with hp
        ok_inj hm
        unfold certcheck_word.Lits.push at hp
        peel_bind hp as v' with hv
        have e3 := Result.ok_injective hp
        intro p hpm
        rw [← hm.1, ← e3] at hpm
        have hpm' : p ∈ v'.val := hpm
        rw [BeamcProofs.Ssa.push_ok _ _ _ hv] at hpm'
        rcases List.mem_append.mp hpm' with hpm' | hpm'
        · exact inv p hpm'
        · rw [List.mem_singleton] at hpm'
          subst hpm'
          exact ⟨step, hep ▸ BeamcProofs.CertCheck.WalkRecord.lit_ep_mem ho⟩
  · rintro ⟨w, b, j⟩ ⟨w', b'⟩ inv hb
    unfold certcheck_mach.path_check.premises_loop.body at hb
    dsimp only at hb inv ⊢
    split at hb
    · split at hb
      · peel_bind hb as i3
        peel_bind hb as i4
        peel_bind hb as wp
        peel_bind hb as ⟨l2, ok2⟩
        peel_bind hb as i5
        simp at hb
      · ok_inj hb; rw [← hb.1]; exact inv
    · ok_inj hb; rw [← hb.1]; exact inv
  · unfold certcheck_word.Lits.new at h0
    have e0 := Result.ok_injective h0
    intro p hp
    rw [← e0] at hp
    simp at hp

/-- An accepted replay stands at a recorded literal before the next unpaired barrier. -/
theorem derive_decision_at {ar T : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {px : BeamcCore.Opt.certfmt.PathExt} {step first count cond : Std.U32} {holds : Bool}
    {work work' : Std.U64}
    (h : certcheck_mach.path_check.derive_decision ar ps px step first count cond holds work
      = ok (true, T, work')) :
    ∃ lit pol ep, certcheck_mach.path_check.lit_ep_of ps step = ok (some (lit, pol, ep)) ∧
      certcheck_mach.path_check.before_next_bar ps ep = ok true := by
  unfold certcheck_mach.path_check.derive_decision at h
  peel_bind h as ⟨o, ar1, work1⟩ with hr
  cases o with
  | none => simp at h
  | some st =>
  unfold certcheck_mach.path_check.derive_run at hr
  peel_bind hr as o with ho
  cases o with
  | none => simp at hr
  | some x =>
    obtain ⟨lit, pol, ep⟩ := x
    dsimp only at hr
    peel_bind hr as b with hb
    cases b with
    | false => simp at hr
    | true => exact ⟨lit, pol, ep, ho, hb⟩

/-! ## The epoch's facts, at a valuation that knows the condition -/

/-- What a decision reads of its epoch: the premises `RuleSoundRun` and `DeriveSoundThm` share. -/
structure EpochRun (f : BeamcCore.Opt.ssa.SsaFunction) (V : BeamcProofs.SsaSym.Env)
    (a : BeamcCore.Opt.ssa_sym.sym.Arena) (ps : certcheck_mach.path_check.P) (ep : Std.U32) (E : WEnv)
    (ρ : Nat → BitVec 64) : Prop where
  path : PathVal (wArena a) E ρ
  epoch : E.epoch = ep.val
  sem : ValSem f V a E
  now : ∀ now, certcheck_mach.path_check.lits_at ps ep = ok now →
    LitsTrue ρ now ∧ LitsLive E a now ∧ ∀ alive, WexpandSideAt f V E ρ a now alive ep
  lit : ∀ step lit pol, (step, lit, pol, ep) ∈ ps.lit_at.val → LitTrue ρ lit.val pol ∧ LiveSub E a lit
  entries : EntriesOk WexpandSideAt f V E ρ a ps ep
  facts : RunFacts V ps ep a E ρ

/-- **`EpochOk` gives them, with the condition's value in `valNode`.** -/
theorem EpochOk.run {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {a : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P} {ep : Std.U32}
    (h : EpochOk S f V a ps ep) (small : a.nodes.val.length ≤ 4294967295) (nov : a.overflow = false)
    (lin : LitsIn S a) (src : SrcFreshNone V) {i : Nat}
    (hi : (denoteFails (absArena a) V i).isSome ∨ (denote (absArena a) V i).isSome) :
    ∃ (E : WEnv) (ρ : Nat → BitVec 64), EpochRun f V a ps ep E ρ ∧ (E.valNode i).isSome := by
  obtain ⟨E, ρ, pv, hep, vs, es, al, now, ent, cmp, ltOk, pb⟩ := h
  have pv' : PathVal (wArena a) (fillVal V a E) ρ := fillVal_pathVal pv
  have es' : EnvSpan S V ps.gc_epochs.val (fillVal V a E) := es.keep rfl rfl rfl rfl fun _ _ h => h
  refine ⟨fillVal V a E, ρ,
    { path := pv', epoch := hep, sem := fillVal_valSem vs, now := fun nw hn => ?_,
      lit := fun st l p e => ⟨(ent st l p e).1, (ent st l p e).2.1⟩, entries := fun pre hpre => ?_,
      facts := RunFacts.of_epoch pv' es'.toEnvSide al lin cmp ltOk (fun floor hf y h1 h2 nw hn g alive =>
        wexpandSideAt_of (f := g) (pathVal_epoch pv' y.val) small nov
          (es'.at_ (y := y.val) (by rw [show (fillVal V a E).epoch = ep.val from hep]; exact noGc_of_floor hf h1 h2)) lin src
          rfl (now nw hn).2.2.2 alive)
        (fun cond v hv hlv hq t w hvn => by
          have hvnode : ((wArena a)[cond.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true := by
            simp [wArena, List.getElem?_map, hv, BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf,
              BeamcProofs.RouteB.Checker.MachInv.decodeLeaf, BeamcProofs.SsaSym.W.ofExtracted,
              BeamcProofs.SsaSym.W.isValueNode]
          obtain ⟨t', w', hE, -⟩ := pv.value cond.val hlv hvnode
          have heq := fillVal_old (V := V) (a := a) hE
          rw [heq] at hvn
          cases hvn
          exact pb cond v hv hlv hq t w hE) }, fillVal_isSome hi⟩
  · obtain ⟨lt, ll, -, lf⟩ := now nw hn
    exact ⟨lt, ll, wexpandSideAt_of pv' small nov es'.toEnvSide lin src hep lf⟩
  · have key : ∀ p ∈ pre.v.val, LitTrue ρ p.1.val p.2 ∧ LiveSub E a p.1 ∧ p.1.val < a.nodes.val.length ∧
        LitFlag (wArena a) ρ p.1.val := fun p hp => by
      obtain ⟨st, e⟩ := hpre p hp
      exact ent st _ _ e
    exact ⟨fun p hp => (key p hp).1, fun p hp => (key p hp).2.1,
      wexpandSideAt_of pv' small nov es'.toEnvSide lin src hep fun p hp => (key p hp).2.2.2⟩

/-! ## The decision rule -/

/-- **`DECIDE-SOUND` (c)**: under the run invariant `Ok`, an accepted decision says what the src
condition is. `SrcFreshNone`: the cut route's src environment gives `Fresh` nodes no value. -/
theorem justifiesFails_ok {S : Nat → Prop} {f : BeamcCore.Opt.ssa.SsaFunction}
    {V : BeamcProofs.SsaSym.Env} (src : SrcFreshNone V) : JustifiesFails V (Ok S f V) := by
  intro ar ps px d node holds w ar' w' h nov bound
  obtain ⟨pre, wf, nov0⟩ := jframe_forall' _ _ _ _ _ _ _ _ _ h nov bound
  refine ⟨pre, wf, nov0, fun hok hdef => ?_⟩
  obtain ⟨-, awf, lin, dec, eps⟩ := hok
  unfold certcheck_mach.path_check.justifies at h
  cases d with
  | Const =>
    dsimp only at h
    peel_bind h as n with hn
    have hn' := BeamcProofs.CertCheck.ArenaOk.get_ok hn
    cases n
    case BoolC b =>
      ok_inj h
      obtain ⟨hb, rfl, -⟩ := h
      have hb' : b = holds := by simpa using hb
      subst hb'
      right
      unfold denote
      simp [absArena, List.getElem?_map, hn', BeamcProofs.SsaSym.Ext.absNode]
    all_goals simp at h
  | FromTgtWord step rule first count =>
    dsimp only at h
    peel_bind h as o with ho
    cases o with
    | none => simp at h
    | some x =>
    obtain ⟨lit, pol, ep⟩ := x
    dsimp only at h
    peel_bind h as b with hb
    cases b with
    | false => simp at h
    | true =>
    simp only [if_true] at h
    peel_bind h as o1 with hp
    cases o1 with
    | none => simp at h
    | some l =>
    dsimp only at h
    obtain ⟨E, ρ, r, hsome⟩ := (eps _ _ _ _ ho hb).run awf.2 nov lin src hdef
    have hlit := BeamcProofs.CertCheck.WalkRecord.lit_ep_mem ho
    obtain ⟨lt, ll, side⟩ := r.entries l (premises_mem hp)
    obtain ⟨lt1, ll1⟩ := r.lit _ _ _ hlit
    exact (word_rule_sound rule ar ps l node lit holds pol ep w ar' w' f V E ρ h nov ⟨step, pol, hlit⟩
      r.path r.epoch r.sem lt (fun now hn => (r.now now hn).1) lt1 hsome
      ll1 ll (fun now hn => (r.now now hn).2.1) awf
      (fun alv _ now hn => (r.now now hn).2.2 _) (fun alv _ => side _) r.facts).denote_eq r.sem
  | Derive step first count =>
    dsimp only at h
    obtain ⟨lit, pol, ep, ho, hb⟩ := derive_decision_at h
    obtain ⟨E, ρ, r, hsome⟩ := (eps _ _ _ _ ho hb).run awf.2 nov lin src hdef
    exact (BeamcProofs.RouteB.Derive.derive_decision_sound Wexpand.wexpandSoundThm ar ps px step first
      count node holds w ar' w' lit pol ep f V E ρ h nov ho r.path r.epoch r.sem r.entries awf hsome
      dec r.facts).denote_eq r.sem
  | _ => simp at h

end BeamcProofs.RouteB.Cut.Word
